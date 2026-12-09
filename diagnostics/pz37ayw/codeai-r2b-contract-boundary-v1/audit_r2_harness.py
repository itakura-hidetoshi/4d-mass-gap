#!/usr/bin/env python3
"""Rebind actual AYV Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYV_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert re.fullmatch(r"sha256:[0-9a-f]{64}",rt["artifact_digest"]) and 0<rt["artifact_bytes"]<=1048576
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def archive(label,aid,size,digest,run,head,retain=True):
    assert re.fullmatch(r"[0-9a-f]{64}",digest) and type(size) is int and size>0
    a=read("/actions/artifacts/"+str(aid))
    assert a["size_in_bytes"]==size and a["digest"]=="sha256:"+digest and not a["expired"]
    assert a["workflow_run"]["id"]==run and a["workflow_run"]["head_sha"]==head
    try:
        urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(aid)+"/zip",headers=headers),timeout=30)
        raise RuntimeError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as res:
        raw=res.read(size+1)
    assert len(raw)==size and sha(raw)==digest
    if retain: (out/label).write_bytes(raw)
    z=zipfile.ZipFile(io.BytesIO(raw))
    assert z.testzip() is None
    return z
def success(runid,jobid,head):
    run=read("/actions/runs/"+str(runid))
    assert run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="success"
    job=read("/actions/jobs/"+str(jobid))
    assert job["run_id"]==runid and job["status"]=="completed" and job["conclusion"]=="success"
# R2 failed before any new mathematical observation; preserve exact evidence.
f=cfg["failed_r2_harness"]
run=read("/actions/runs/"+str(f["run"]))
job=read("/actions/jobs/"+str(f["job"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={x["name"]:x["conclusion"] for x in job["steps"]}
assert steps["Replay complete AYW R1 terminal failure and exact five-span repair"]=="success"
assert steps["Verify exact full cache and no-build requested imports"]=="success"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
assert steps["Preserve all candidate and cache evidence"]=="success"
# Read actual historical logs through GitHub's redirect without forwarding credentials.
try:
    urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/jobs/"+str(f["job"])+"/logs",headers=headers),timeout=30)
    raise RuntimeError("expected job logs redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as res: log=res.read(8000001)
assert len(log)<=8000000
assert f["obstruction"].encode() in log and b"CODEAI_FULL_SOURCE_OBSERVATION {" not in log and b"CODEAI_INTERNAL_MCP_GATE {" not in log
(out/"ayw-r2-job.log").write_bytes(log)
a=f["compact"];b=f["full"]
with archive("AYW-R2-compact.zip",a["artifact"],a["bytes"],a["digest"],f["run"],f["head"]) as c, archive("AYW-R2-full.zip",b["artifact"],b["bytes"],b["digest"],f["run"],f["head"],retain=False) as z:
    index=json.loads(c.read("full-evidence-index.json"))
    assert sha(c.read("full-evidence-index.json"))==f["full_index_sha256"]
    included=[x for x in index if x["included"] is True]
    assert len(index)==f["full_index"] and len({x["path"] for x in index})==len(index)
    assert len(included)==f["compact_files"] and set(c.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    assert set(z.namelist())=={x["path"] for x in index}
    for item in index:
        data=z.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        if item["included"]: assert c.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as inner: assert inner.testzip() is None
    assert c.read("fixed-head.txt").decode().strip()==f["head"]
    assert sha(c.read("fixed-pack.json"))==f["fixed_pack_sha256"]
    assert sha(c.read("ayw-r1-repair-replay.json"))==f["r1_replay_sha256"]
    assert sha(c.read("ayv-parent-replay.json"))==f["parent_replay_sha256"]
    assert not any("mcp-observation" in n or n.startswith("AYW/") for n in z.namelist())
    oldpack=json.loads(c.read("fixed-pack.json"))
    assert oldpack["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    assert oldpack["imports"]==pack["imports"] and oldpack["baseline_commit"]==pack["baseline_commit"]
    assert oldpack["groups"][0]["candidates"][0]["blob"]==f["candidate_blob"]
    candidate=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert blob(candidate)==f["candidate_blob"] and sha(candidate)==f["candidate_sha256"]
    prev=json.loads(c.read("ayw-r1-repair-replay.json"))
    assert prev["target_contract_preserved"] and prev["terminal"] and prev["revised_sha256"]==sha(candidate)
    receipt={"head":f["head"],"candidate_sha256":sha(candidate),"candidate_blob":blob(candidate),"mcp_observed":False,"full_index_verified":len(index),"compact_files_verified":len(included),"obstruction":f["obstruction"],"log_sha256":sha(log),"full_original_downloaded_in_this_run":True}
    (out/"ayw-r2-harness-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("AYW_R2_HARNESS_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
