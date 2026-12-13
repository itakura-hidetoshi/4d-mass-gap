#!/usr/bin/env python3
"""Reobserve the BAN parent and replay exact historical proof/failure archives before BAO."""
import hashlib, json, os, shutil, subprocess, sys, tempfile, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
p=pack["codeai_repair"]["ban_parent"]; ci=pack["codeai_repair"]["baseline_ci"]
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def download(pin,dest):
    a=read("/actions/artifacts/"+str(pin["artifact"]))
    assert a["id"]==pin["artifact"] and not a["expired"] and a["size_in_bytes"]==pin["bytes"] and a["digest"]=="sha256:"+pin["digest"]
    assert a["workflow_run"]["id"]==pin["run"] and a["workflow_run"]["head_sha"]==pin["head"]
    req=urllib.request.Request(root+"/actions/artifacts/"+str(a["id"])+"/zip",headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
        raise AssertionError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as r: raw=r.read(pin["bytes"]+1)
    assert len(raw)==pin["bytes"] and sha(raw)==pin["digest"]
    dest.write_bytes(raw)
    with zipfile.ZipFile(dest) as z: assert z.testzip() is None
def success(run,job,head):
    a=read("/actions/runs/"+str(run)); b=read("/actions/jobs/"+str(job))
    assert a["head_sha"]==head and a["status"]=="completed" and a["conclusion"]=="success"
    assert b["run_id"]==run and b["status"]=="completed" and b["conclusion"]=="success"
    return b
sjob=success(p["run"],p["job"],p["head"])
ijob=success(ci["independent_run"],ci["independent_job"],ci["formal_head"])
success(ci["run_id"],ci["job_id"],ci["head_sha"])
assert sjob["runner_id"]==p["runner_id"] and ijob["runner_id"]==ci["independent_runner_id"] and sjob["runner_id"]!=ijob["runner_id"]
rt=json.loads(os.environ["BAN_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert rt["artifact_id"]==p["publication"]["artifact"] and rt["artifact_digest"]=="sha256:"+p["publication"]["digest"]
assert rt["verified_receipt_sha256"]==p["verified_receipt_sha256"] and rt["published_receipt_sha256"]==p["published_receipt_sha256"]
source=Path(p["source_file"])
assert sha(source.read_bytes())==p["source_sha256"] and blob(source.read_bytes())==p["source_blob"]
oldpath=Path("diagnostics/pz37ban/codeai-r3-yoshida-integrated-entropy-propagation-v1")
assert not oldpath.exists()
oldpath.parent.mkdir(parents=True,exist_ok=True)
shutil.copytree(Path("_ban_history")/oldpath,oldpath)
oldpack=oldpath/"pack-r3.json"
assert blob(oldpack.read_bytes())==p["old_pack_blob"]
audit=Path("_ban_cert/diagnostics/pz37ban/r3-certification-20261213/audit_saved_evidence.py")
assert blob(audit.read_bytes())==p["audit_blob"]
with tempfile.TemporaryDirectory(prefix="ban-parent-",dir=os.environ["RUNNER_TEMP"]) as temp:
    t=Path(temp)
    for name in ("full","compact","delta","log","publication"):
        download(p[name],t/(name+".zip"))
    saved=subprocess.check_output([sys.executable,str(audit),"--full",str(t/"full.zip"),"--compact",str(t/"compact.zip"),"--delta",str(t/"delta.zip"),"--log",str(t/"log.zip"),"--source",str(source)],text=True,timeout=600)
    observed=json.loads(saved)
    assert observed["status"]=="VERIFIED_SAVED_BAN_SANDBOX_AND_INDEPENDENT_EVIDENCE"
    assert observed["full_files"]==68 and observed["compact_files"]==69 and observed["independent_files"]==8 and observed["history_receipts"]==50
    assert observed["errors"]==observed["warnings"]==observed["sorryAx"]==0 and len(observed["axioms"])==6
    (out/"ban-saved-byte-audit.json").write_text(json.dumps(observed,sort_keys=True,indent=2)+"\n")
    with zipfile.ZipFile(t/"publication.zip") as z:
        assert set(z.namelist())=={"verified-receipt.json","published-receipt.json"}
        v=z.read("verified-receipt.json"); q=z.read("published-receipt.json")
        assert sha(v)==p["verified_receipt_sha256"] and sha(q)==p["published_receipt_sha256"]
        verified=json.loads(v); published=json.loads(q)
        assert all(published[k]==x for k,x in verified.items())
        assert published["merged_commit"]==pack["baseline_commit"] and published["binding"]["tree"]==pack["codeai_repair"]["baseline_tree"]
        assert published["binding"]["math_tree"]==pack["baseline_mgap4d_tree"] and published["audit"]==observed["axioms"]
        assert published["cache_validation"]=="exact_no_build_imports_success"
        assert published["head"]==ci["formal_head"] and published["test_merge"]==ci["test_merge"] and published["pr"]==ci["formal_pr"]
        assert published["artifact_id"]==ci["independent_artifact"] and published["artifact_digest"]==ci["independent_digest"]
    with zipfile.ZipFile(t/"full.zip") as f:
        assert f.read("fixed-pack.json")==oldpack.read_bytes()
        original_rt=json.loads(f.read("baseline-cache-receipt.json"))["runtime"]
        env={**os.environ,"PACK":str(oldpack),"RUNNER_TEMP":str(t),"BAM_CACHE_RECEIPT":json.dumps(original_rt)}
        for script in ("audit_parent.py","audit_r2_failure.py"):
            subprocess.run([sys.executable,str(oldpath/script)],env=env,check=True,timeout=3600)
        assert len(p["historical_receipts"])==50
        for name,digest in p["historical_receipts"].items():
            raw=(t/"warm-evidence"/name).read_bytes()
            assert sha(raw)==digest and raw==f.read(name),name
            (out/name).write_bytes(raw)
    receipt={"canonical":pack["baseline_commit"],"source_blob":p["source_blob"],"source_sha256":p["source_sha256"],"sandbox_verified":True,"independent_verified":True,"publication_verified":True,"historical_actual_archives_rechecked":True,"historical_receipts":p["historical_receipts"],"sandbox_runner_id":sjob["runner_id"],"independent_runner_id":ijob["runner_id"]}
    (out/"ban-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAN_PARENT_AND_EXACT_HISTORICAL_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
