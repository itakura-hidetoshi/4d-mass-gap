#!/usr/bin/env python3
"""Replay exact BAM parent artifacts, including the actual ancestor archives."""
import hashlib, io, json, os, shutil, subprocess, sys, tempfile
import urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
p=pack["codeai_repair"]["parent_sandbox"]; ci=pack["codeai_repair"]["baseline_ci"]
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(exist_ok=True,parents=True)
history=Path("_bam_history/diagnostics/pz37bam")
auditdir=history/"r2-certification-20261213"
oldpath=Path("diagnostics/pz37bam/codeai-r2-yoshida-two-refresh-entropy-v1")
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res: return json.load(res)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def download(pin,run,head,dest):
    a=read("/actions/artifacts/"+str(pin["artifact"]))
    assert a["id"]==pin["artifact"] and a["size_in_bytes"]==pin["bytes"] and a["digest"]=="sha256:"+pin["digest"] and not a["expired"]
    assert a["workflow_run"]["id"]==run and a["workflow_run"]["head_sha"]==head
    req=urllib.request.Request(root+"/actions/artifacts/"+str(a["id"])+"/zip",headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
        raise AssertionError("expected artifact redirect")
    except urllib.error.HTTPError as exc:
        assert exc.code in (301,302,303,307,308)
        location=exc.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as res: raw=res.read(pin["bytes"]+1)
    assert len(raw)==pin["bytes"] and sha(raw)==pin["digest"]
    with zipfile.ZipFile(io.BytesIO(raw)) as z: assert z.testzip() is None
    dest.write_bytes(raw)
def success(run,job,head):
    a=read("/actions/runs/"+str(run)); b=read("/actions/jobs/"+str(job))
    assert a["head_sha"]==head and a["status"]=="completed" and a["conclusion"]=="success"
    assert b["run_id"]==run and b["status"]=="completed" and b["conclusion"]=="success"
    return b
sjob=success(p["run"],p["job"],p["head"])
ijob=success(ci["independent_run"],ci["independent_job"],ci["formal_head"])
success(ci["run_id"],ci["job_id"],ci["head_sha"])
assert sjob["runner_id"]==p["runner_id"] and ijob["runner_id"]==ci["independent_runner_id"] and sjob["runner_id"]!=ijob["runner_id"]
rt=json.loads(os.environ["BAM_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert rt["artifact_id"]==p["publication"]["artifact"] and rt["artifact_digest"]=="sha256:"+p["publication"]["digest"]
assert rt["published_receipt_sha256"]==p["publication"]["published_sha256"] and rt["verified_receipt_sha256"]==p["publication"]["verified_sha256"]
for file,expected in {"audit_sandbox.py":"12c0cf85a7b6c0faa5759156f7a103581d88c36c","audit_independent.py":"85d86410efcbe8503619942c19f7fb1fb6f14cc9","audit_publication.py":"f6c410f6163d7560cd147beb11d0523a9f98ef1b"}.items():
    assert blob((auditdir/file).read_bytes())==expected
source=Path("MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonTwoRefreshEntropyV5_PZ37BAM.lean")
assert blob(source.read_bytes())==p["source_blob"] and sha(source.read_bytes())==p["source_sha256"]
assert not oldpath.exists()
oldpath.parent.mkdir(parents=True,exist_ok=True)
shutil.copytree(history/oldpath.name,oldpath)
with tempfile.TemporaryDirectory(prefix="bam-parent-",dir=os.environ["RUNNER_TEMP"]) as tmp:
    t=Path(tmp)
    download(p["full_original"],p["run"],p["head"],t/"full.zip")
    download(p,p["run"],p["head"],t/"compact.zip")
    download(p["independent_delta"],ci["independent_run"],ci["formal_head"],t/"delta.zip")
    download(p["independent_log"],ci["independent_run"],ci["formal_head"],t/"log.zip")
    download(p["publication"],ci["run_id"],ci["head_sha"],t/"publication.zip")
    with zipfile.ZipFile(t/"full.zip") as full:
        oldpack=full.read("fixed-pack.json")
        assert oldpack==(oldpath/"pack-r2.json").read_bytes() and blob(oldpack)==p["historical_pack_blob"]
        oldrt=json.loads(full.read("baseline-cache-receipt.json"))["runtime"]
        env={**os.environ,"PACK":str(oldpath/"pack-r2.json"),"RUNNER_TEMP":str(t),"BAL_CACHE_RECEIPT":json.dumps(oldrt)}
        subprocess.run([sys.executable,str(oldpath/"audit_parent.py")],env=env,check=True,timeout=2200)
        subprocess.run([sys.executable,str(oldpath/"audit_r1_failure.py")],env=env,check=True,timeout=600)
        for name,digest in p["historical_receipts"].items():
            raw=(t/"warm-evidence"/name).read_bytes()
            assert sha(raw)==digest and raw==full.read(name),name
            (out/name).write_bytes(raw)
    def execute(script,args,target):
        subprocess.run([sys.executable,str(auditdir/script),*map(str,args),"--output",str(t/target)],check=True,timeout=600)
        raw=(t/target).read_bytes()
        assert json.loads(raw)==json.loads((auditdir/target).read_bytes()),target
        (out/("bam-"+target)).write_bytes(raw)
    execute("audit_sandbox.py",["--full",t/"full.zip","--compact",t/"compact.zip","--metadata",auditdir/"sandbox-metadata.json","--source",source],"sandbox-audit.json")
    execute("audit_independent.py",["--delta",t/"delta.zip","--log",t/"log.zip","--metadata",auditdir/"independent-metadata.json","--source",source,"--sandbox-audit",t/"sandbox-audit.json"],"independent-audit.json")
    execute("audit_publication.py",["--publication",t/"publication.zip","--metadata",auditdir/"publication-metadata.json","--delta",t/"delta.zip","--independent-audit",t/"independent-audit.json"],"publication-audit.json")
    assert len(p["historical_receipts"])==47
    receipt={"canonical":pack["baseline_commit"],"source_blob":p["source_blob"],"source_sha256":p["source_sha256"],"historical_receipts":p["historical_receipts"],"historical_actual_archives_rechecked":True,"sandbox_verified":True,"independent_verified":True,"publication_verified":True,"full_index_verified":62,"compact_files_verified":63,"independent_files_verified":8,"sandbox_runner_id":sjob["runner_id"],"independent_runner_id":ijob["runner_id"]}
    (out/"bam-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAM_PARENT_AND_EXACT_HISTORICAL_AUDIT_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
