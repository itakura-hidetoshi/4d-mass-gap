#!/usr/bin/env python3
"""Bind the unchanged R2 candidate and its actual pre-MCP budget rejection."""
import hashlib, io, json, os, urllib.request, urllib.error, zipfile
from pathlib import Path
pack_path=Path(os.environ["PACK"])
pack=json.loads(pack_path.read_text())
prior=pack["codeai_repair"]["prior_infrastructure_failure"]
entry=pack["groups"][0]["candidates"][0]
candidate=(pack_path.parent/"candidate-r3.lean.txt").read_bytes()
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
run=read("/actions/runs/"+str(prior["run"]))
assert run["head_sha"]==prior["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(prior["job"]))
assert job["run_id"]==prior["run"] and job["conclusion"]=="failure"
art=read("/actions/artifacts/"+str(prior["artifact"]))
assert art["workflow_run"]["id"]==prior["run"] and art["workflow_run"]["head_sha"]==prior["head"]
assert art["size_in_bytes"]==prior["bytes"] and art["digest"]=="sha256:"+prior["digest"] and not art["expired"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(prior["artifact"])+"/zip",headers=headers),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as res:
    raw=res.read(prior["bytes"]+1)
assert len(raw)==prior["bytes"] and sha(raw)==prior["digest"]
(out/"R2-original.zip").write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None
    assert z.read("R1-original.zip")== (out/"R1-original.zip").read_bytes()
    assert json.loads(z.read("r1-repair-replay.json"))==json.loads((out/"r1-repair-replay.json").read_text())
    old_candidate=z.read("AYI/AYIR2A0/Candidate.lean")
    rec=json.loads(z.read("AYI/AYIR2A0/receipt.json"))
    summary=json.loads(z.read("summary.json"))
    old_pack=json.loads(z.read("fixed-pack.json"))
    assert z.read("fixed-head.txt").decode().strip()==prior["head"]
    assert rec["mcp_obstruction"]==prior["error"] and rec["mcp_gate"]=="HOLD"
    assert rec["direct_called"] is False and rec.get("full_source_evaluation") is None
    assert rec["sha256"]==sha(old_candidate) and rec["blob"]==blob(old_candidate)
    assert summary["mcp_calls"]==0 and not summary["winners"]
    assert old_pack["codeai_repair"]["max_same_source_observations"]==prior["old_observation_budget"]==30
    assert old_pack["baseline_commit"]==pack["baseline_commit"]
    assert old_pack["baseline_blobs"]==pack["baseline_blobs"]
    assert old_pack["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    assert old_pack["groups"][0]["candidates"][0]["blob"]==entry["blob"]
    old_cfg=dict(old_pack["codeai_repair"])
    new_cfg=dict(pack["codeai_repair"])
    old_cfg.pop("max_same_source_observations")
    new_cfg.pop("max_same_source_observations")
    new_cfg.pop("prior_infrastructure_failure")
    assert old_cfg==new_cfg
assert old_candidate==candidate and blob(candidate)==entry["blob"]==prior["candidate_blob"]
assert sha(candidate)==prior["candidate_sha256"] and len(candidate.splitlines())==390
limit=pack["codeai_repair"]["max_same_source_observations"]
assert type(limit) is int and 1<=limit<=16 and limit==prior["new_observation_budget"]
receipt={"r2_digest":sha(raw),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"old_observation_budget":prior["old_observation_budget"],"new_observation_budget":limit,"mcp_calls":summary["mcp_calls"],"obstruction":prior["error"],"source_unchanged":True}
(out/"r2-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYI_R2_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
