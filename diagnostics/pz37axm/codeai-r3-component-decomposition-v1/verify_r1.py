#!/usr/bin/env python3
"""Preserve the exact AXM R1 pre-Lean infrastructure failure, without replay."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["prior_infrastructure_failure"]
api=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
def req(path):
    return urllib.request.Request(api+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
def read(path):
    with urllib.request.urlopen(req(path),timeout=30) as r: return json.load(r)
run=read("/actions/runs/"+str(f["run"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(f["job"]))
assert job["run_id"]==f["run"] and job["conclusion"]=="failure"
assert any(s["name"]=="Evaluate full source before any CodeAI repair; MCP first and direct Lean second" and s["conclusion"]=="failure" for s in job["steps"])
arts=read("/actions/runs/"+str(f["run"])+"/artifacts")["artifacts"]
a=next(a for a in arts if a["id"]==f["artifact"])
assert not a["expired"] and a["size_in_bytes"]==f["zip_bytes"] and a["digest"]=="sha256:"+f["zip_sha256"] and a["workflow_run"]["head_sha"]==f["head"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(req("/actions/artifacts/"+str(f["artifact"])+"/zip"),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as r: data=r.read(f["zip_bytes"]+1)
assert len(data)==f["zip_bytes"] and hashlib.sha256(data).hexdigest()==f["zip_sha256"]
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert z.testzip() is None and sorted(z.namelist())==f["entries"]
assert pack["prior_terminal_failure"]["source_blob"]==f["candidate_blob"] and len(pack["groups"][0]["declarations"])==f["unobserved_declarations"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
(out/"prior-r1-infrastructure-failure.json").write_text(json.dumps({"fixed":f,"status":"SUCCESS","candidate_evaluation":"NOT_EXECUTED"},indent=2,sort_keys=True)+"\n")
print("AXM_R1_INFRASTRUCTURE_EVIDENCE_SUCCESS",f["zip_bytes"],f["unobserved_declarations"],flush=True)
