#!/usr/bin/env python3
"""Preserve and re-evaluate AYJ R2 pre-MCP path failure, without changing its candidate."""
import hashlib, io, json, os, subprocess, urllib.request, urllib.error, zipfile
from pathlib import Path

pack_path=Path(os.environ["PACK"])
pack=json.loads(pack_path.read_text())
entry=pack["groups"][0]["candidates"][0]
candidate=Path(entry["path"]).read_bytes()
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
head="d6cb6ac4d0b5798c3fa1d9e6826b5a03dc745935"
runid=48054644692
jobid=147436999054
artifact=16164582544
size=5120
digest="bd73a77d2b74e8ec4c31bdbbab0dfdb17bbc722bb69d3a7ff2f1a3b29fbb6473"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
run=read("/actions/runs/"+str(runid))
job=read("/actions/jobs/"+str(jobid))
assert run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==runid and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert steps["Restore immutable diagnostic inputs without replay"]=="failure"
assert steps["Bind pack and source pins"]=="skipped"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="skipped"
assert steps["Preserve all candidate and cache evidence"]=="success"
art=read("/actions/artifacts/"+str(artifact))
assert art["workflow_run"]["id"]==runid and art["workflow_run"]["head_sha"]==head
assert art["size_in_bytes"]==size and art["digest"]=="sha256:"+digest and not art["expired"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(artifact)+"/zip",headers=headers),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as res:
    raw=res.read(size+1)
assert len(raw)==size and sha(raw)==digest
(out/"AYJ-R2-original.zip").write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and set(z.namelist())=={"fixed-head.txt","fixed-pack.json"}
    assert z.read("fixed-head.txt").decode().strip()==head
    original=z.read("fixed-pack.json")
    assert blob(original)=="bb2fffe3ef9ad07d025a920eb27e062d4d5b1345"
    old_pack=json.loads(original)
    old_candidate=old_pack["groups"][0]["candidates"][0]
    assert old_candidate["path"]=="diagnostics/pz37ayj/codeai-r2-marginal-mutual-information-v1/candidate.lean.txt"
    assert old_candidate["blob"]==entry["blob"]==blob(candidate)=="d844080c12bed7552ce28ac7379b9282e001c709"
    old_candidate["path"]=entry["path"]
    assert old_pack==pack
    assert sha(candidate)=="05bf09ce84162bbe3f45bffd80ce51444a2a34f1c76dace8c78c5ac877bc4fff"
    assert len(candidate.splitlines())==427
old_workflow=(pack_path.parent/"r2-original-workflow.yml.txt").read_bytes()
assert blob(old_workflow)=="40ff53ef61978e20ae75b49804abef1217c6213f"
bad="diagnostics/pz37avl/codeai-r24-full-evaluation-v1"
good="diagnostics/pz37avl/codeai-r14-full-evaluation-v1"
assert old_workflow.decode().count(bad)==6
new_workflow=Path(".github/workflows/lean-warm-sandbox-reusable-ayj-codeai-r2b-marginal-mutual-information-v1.yml").read_text()
assert bad not in new_workflow and new_workflow.count(good)==6
assert subprocess.check_output(["git","-C","_r14_snapshot","rev-parse","HEAD"],text=True).strip()=="235056b6c2451b6d3a13851c7fe080e6499a6efd"
assert blob(Path(good,"run_codeai.py").read_bytes())=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
prior=json.loads((out/"ayj-r1-repair-replay.json").read_text())
assert prior["candidate_blob"]==blob(candidate) and prior["candidate_sha256"]==sha(candidate) and len(prior["protected"])==26
receipt={"r2_digest":sha(raw),"r2_head":head,"r2_run":runid,"r2_job":jobid,"old_workflow_blob":blob(old_workflow),"bad_path_occurrences":6,"corrected_path_occurrences":6,"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"mcp_evaluation_reached":False}
(out/"ayj-r2-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYJ_R2_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
