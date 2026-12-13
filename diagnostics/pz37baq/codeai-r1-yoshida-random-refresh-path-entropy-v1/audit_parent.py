#!/usr/bin/env python3
"""Exact BAP parent certification and immutable historical replay for BAQ."""
import hashlib,json,os,shutil,subprocess,sys,tempfile,urllib.request,urllib.error,zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]; p=cfg["bap_parent"]; ci=cfg["baseline_ci"]
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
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
rt=json.loads(os.environ["BAP_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert rt["artifact_id"]==p["publication"]["artifact"] and rt["artifact_digest"]=="sha256:"+p["publication"]["digest"]
assert rt["verified_receipt_sha256"]==p["verified_receipt_sha256"] and rt["published_receipt_sha256"]==p["published_receipt_sha256"]
source=Path(p["source_file"])
assert sha(source.read_bytes())==p["source_sha256"] and blob(source.read_bytes())==p["source_blob"]
oldpath=Path("diagnostics/pz37bap/codeai-r4-yoshida-random-scan-entropy-convexity-v1")
assert not oldpath.exists()
oldpath.parent.mkdir(parents=True,exist_ok=True)
shutil.copytree(Path("_bap_history")/oldpath,oldpath)
oldpack=oldpath/"pack-r4.json"
assert blob(oldpack.read_bytes())==p["old_pack_blob"]
assert blob((oldpath/"audit_r3_warning.py").read_bytes())==p["r3_warning_script_blob"]
r3path=Path("diagnostics/pz37bap/codeai-r3-yoshida-random-scan-entropy-convexity-v1")
r3pack=r3path/"pack-r3.json"
assert blob(r3pack.read_bytes())=="4c9d3232152746c7936d2d151ce7e047011b299a"
assert blob((r3path/"candidate.lean.txt").read_bytes())=="d90aeb69a84fc7189d2f2180fe0afdcb66aed9a5"
cert=Path("_bap_cert")/Path("diagnostics/pz37bap/r4-certification-20261213")
sa=cert/"audit_saved_evidence.py"; ia=cert/"audit_independent_evidence.py"
assert blob(sa.read_bytes())==p["sandbox_audit_blob"] and blob(ia.read_bytes())==p["independent_audit_blob"]
with tempfile.TemporaryDirectory(prefix="bap-parent-",dir=os.environ["RUNNER_TEMP"]) as temp:
    t=Path(temp)
    for n in ("full","compact","delta","log","publication"): download(p[n],t/(n+".zip"))
    ss=json.loads(subprocess.check_output([sys.executable,str(sa),"--full",str(t/"full.zip"),"--compact",str(t/"compact.zip")],text=True,timeout=600))
    ii=json.loads(subprocess.check_output([sys.executable,str(ia),"--delta",str(t/"delta.zip"),"--log",str(t/"log.zip"),"--sandbox",str(t/"full.zip")],text=True,timeout=600))
    assert ss==json.loads((cert/"sandbox-audit.json").read_text()) and ii==json.loads((cert/"independent-audit.json").read_text())
    assert ss["full_files"]==73 and ss["compact_files"]==74 and ss["historical_receipts"]==56 and ss["parent_byte_audit_files"]==2 and ii["leaf_files"]==8
    assert ss["source_sha256"]==ii["source_sha256"]==p["source_sha256"] and ss["source_blob"]==ii["source_blob"]==p["source_blob"]
    assert ss["axioms"]==ii["axioms"] and len(ss["axioms"])==10 and all(ss[k]==ii[k]==0 for k in ("errors","warnings","sorryAx"))
    assert ii["tree"]==cfg["baseline_tree"] and ii["math_tree"]==pack["baseline_mgap4d_tree"]
    for name,obj in (("bap-sandbox-byte-audit.json",ss),("bap-independent-byte-audit.json",ii)):
        (out/name).write_text(json.dumps(obj,sort_keys=True,indent=2)+"\n")
    with zipfile.ZipFile(t/"publication.zip") as z,zipfile.ZipFile(t/"delta.zip") as d:
        assert set(z.namelist())=={"verified-receipt.json","published-receipt.json"}
        v=z.read("verified-receipt.json"); q=z.read("published-receipt.json")
        assert sha(v)==p["verified_receipt_sha256"] and sha(q)==p["published_receipt_sha256"]
        verified=json.loads(v); published=json.loads(q); independent=json.loads(d.read("receipt.json"))
        assert all(verified[k]==x for k,x in independent.items()) and all(published[k]==x for k,x in verified.items())
        assert published["merged_commit"]==pack["baseline_commit"] and published["binding"]["tree"]==cfg["baseline_tree"]
        assert published["binding"]["math_tree"]==pack["baseline_mgap4d_tree"] and published["audit"]==ii["axioms"] and published["cache_validation"]=="exact_no_build_imports_success"
        assert published["head"]==ci["formal_head"] and published["test_merge"]==ci["test_merge"] and published["pr"]==ci["formal_pr"]
        assert published["artifact_id"]==ci["independent_artifact"] and published["artifact_digest"]==ci["independent_digest"]
        for x in published["files"]:
            b=d.read("delta/"+x["path"]); assert len(b)==x["size"] and sha(b)==x["sha256"]
    with zipfile.ZipFile(t/"full.zip") as f:
        assert f.read("fixed-pack.json")==oldpack.read_bytes() and f.read("GREEN/BAP.lean")==source.read_bytes()
        original_rt=json.loads(f.read("baseline-cache-receipt.json"))["runtime"]
        env={**os.environ,"PACK":str(r3pack),"RUNNER_TEMP":str(t),"BAO_CACHE_RECEIPT":json.dumps(original_rt)}
        for script in ("audit_parent.py","audit_r1_failure.py","audit_r2_infrastructure.py"):
            subprocess.run([sys.executable,str(r3path/script)],env=env,check=True,timeout=5400)
        subprocess.run([sys.executable,str(oldpath/"audit_r3_warning.py")],env={**env,"PACK":str(oldpack)},check=True,timeout=1800)
        assert len(p["historical_receipts"])==58 and sum(n.endswith("-replay.json") for n in p["historical_receipts"])==56
        for name,digest in p["historical_receipts"].items():
            raw=(t/"warm-evidence"/name).read_bytes()
            assert sha(raw)==digest and raw==f.read(name),name
            (out/name).write_bytes(raw)
    result={"canonical":pack["baseline_commit"],"source_blob":p["source_blob"],"source_sha256":p["source_sha256"],"sandbox_verified":True,"independent_verified":True,"publication_verified":True,"historical_actual_archives_rechecked":True,"historical_receipts":p["historical_receipts"],"sandbox_runner_id":sjob["runner_id"],"independent_runner_id":ijob["runner_id"]}
    (out/"bap-parent-replay.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print("BAP_PARENT_AND_EXACT_HISTORICAL_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
