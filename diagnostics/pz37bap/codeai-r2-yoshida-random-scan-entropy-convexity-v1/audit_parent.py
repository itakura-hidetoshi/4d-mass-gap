#!/usr/bin/env python3
"""Exact BAO parent reobservation, certification byte audit and historical replay."""
import hashlib,json,os,shutil,subprocess,sys,tempfile,urllib.request,urllib.error,zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]; p=cfg["bao_parent"]; ci=cfg["baseline_ci"]
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(exist_ok=True,parents=True)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r: return json.load(r)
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
rt=json.loads(os.environ["BAO_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert rt["artifact_id"]==p["publication"]["artifact"] and rt["artifact_digest"]=="sha256:"+p["publication"]["digest"]
assert rt["verified_receipt_sha256"]==p["verified_receipt_sha256"] and rt["published_receipt_sha256"]==p["published_receipt_sha256"]
source=Path(p["source_file"])
assert sha(source.read_bytes())==p["source_sha256"] and blob(source.read_bytes())==p["source_blob"]
oldpath=Path("diagnostics/pz37bao/codeai-r2-yoshida-volume-uniform-entropy-budget-v1")
assert not oldpath.exists()
oldpath.parent.mkdir(exist_ok=True,parents=True)
shutil.copytree(Path("_bao_history")/oldpath,oldpath)
oldpack=oldpath/"pack-r2.json"
assert blob(oldpack.read_bytes())==p["old_pack_blob"]
cert=Path("_bao_cert/diagnostics/pz37bao/r2-certification-20261213")
sa=cert/"audit_saved_evidence.py"; ia=cert/"audit_independent_evidence.py"
assert blob(sa.read_bytes())==p["sandbox_audit_blob"] and blob(ia.read_bytes())==p["independent_audit_blob"]
with tempfile.TemporaryDirectory(prefix="bao-parent-",dir=os.environ["RUNNER_TEMP"]) as temp:
    t=Path(temp)
    for n in ("full","compact","delta","log","publication"): download(p[n],t/(n+".zip"))
    sandbox=json.loads(subprocess.check_output([sys.executable,str(sa),"--full",str(t/"full.zip"),"--compact",str(t/"compact.zip")],text=True,timeout=600))
    independent=json.loads(subprocess.check_output([sys.executable,str(ia),"--delta",str(t/"delta.zip"),"--log",str(t/"log.zip"),"--sandbox",str(t/"full.zip")],text=True,timeout=600))
    assert sandbox==json.loads((cert/"sandbox-audit.json").read_text()) and independent==json.loads((cert/"independent-audit.json").read_text())
    assert sandbox["status"]=="VERIFIED_SAVED_BAO_R2_SANDBOX_EVIDENCE" and independent["status"]=="VERIFIED_SAVED_BAO_R2_INDEPENDENT_EVIDENCE"
    assert sandbox["full_files"]==68 and sandbox["compact_files"]==69 and sandbox["historical_receipts"]==52 and independent["leaf_files"]==8
    assert sandbox["axioms"]==independent["axioms"] and all(sandbox[k]==independent[k]==0 for k in ("errors","warnings","sorryAx"))
    assert sandbox["source_blob"]==independent["source_blob"]==p["source_blob"] and sandbox["source_sha256"]==independent["source_sha256"]==p["source_sha256"]
    assert independent["tree"]==cfg["baseline_tree"] and independent["math_tree"]==pack["baseline_mgap4d_tree"]
    (out/"bao-sandbox-byte-audit.json").write_text(json.dumps(sandbox,sort_keys=True,indent=2)+"\n")
    (out/"bao-independent-byte-audit.json").write_text(json.dumps(independent,sort_keys=True,indent=2)+"\n")
    with zipfile.ZipFile(t/"publication.zip") as z,zipfile.ZipFile(t/"delta.zip") as d:
        assert set(z.namelist())=={"verified-receipt.json","published-receipt.json"}
        v=z.read("verified-receipt.json"); q=z.read("published-receipt.json")
        assert sha(v)==p["verified_receipt_sha256"] and sha(q)==p["published_receipt_sha256"]
        verified=json.loads(v); published=json.loads(q); delta=json.loads(d.read("receipt.json"))
        assert all(verified[k]==x for k,x in delta.items()) and all(published[k]==x for k,x in verified.items())
        assert published["merged_commit"]==pack["baseline_commit"] and published["binding"]["tree"]==cfg["baseline_tree"]
        assert published["binding"]["math_tree"]==pack["baseline_mgap4d_tree"] and published["audit"]==independent["axioms"]
        assert published["cache_validation"]=="exact_no_build_imports_success"
        assert published["head"]==ci["formal_head"] and published["test_merge"]==ci["test_merge"] and published["pr"]==ci["formal_pr"]
        assert published["artifact_id"]==ci["independent_artifact"] and published["artifact_digest"]==ci["independent_digest"]
        for x in published["files"]:
            b=d.read("delta/"+x["path"]); assert len(b)==x["size"] and sha(b)==x["sha256"]
    with zipfile.ZipFile(t/"full.zip") as f:
        assert f.read("fixed-pack.json")==oldpack.read_bytes() and f.read("GREEN/BAO.lean")==source.read_bytes()
        original_rt=json.loads(f.read("baseline-cache-receipt.json"))["runtime"]
        env={**os.environ,"PACK":str(oldpack),"RUNNER_TEMP":str(t),"BAN_CACHE_RECEIPT":json.dumps(original_rt)}
        for script in ("audit_parent.py","audit_r1_failure.py"):
            subprocess.run([sys.executable,str(oldpath/script)],env=env,check=True,timeout=5400)
        assert len(p["historical_receipts"])==52
        for name,digest in p["historical_receipts"].items():
            raw=(t/"warm-evidence"/name).read_bytes()
            assert sha(raw)==digest and raw==f.read(name),name
            (out/name).write_bytes(raw)
    receipt={"canonical":pack["baseline_commit"],"source_blob":p["source_blob"],"source_sha256":p["source_sha256"],"sandbox_verified":True,"independent_verified":True,"publication_verified":True,"historical_actual_archives_rechecked":True,"historical_receipts":p["historical_receipts"],"sandbox_runner_id":sjob["runner_id"],"independent_runner_id":ijob["runner_id"]}
    (out/"bao-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAO_PARENT_AND_EXACT_HISTORICAL_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
