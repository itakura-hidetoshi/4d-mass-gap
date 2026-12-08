#!/usr/bin/env python3
"""Audit exact R4 infrastructure failure and demonstrate lossless multiline axiom parsing."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
p=Path(os.environ["PACK"])
pack=json.loads(p.read_text())
entry=pack["groups"][0]["candidates"][0]
candidate=Path(entry["path"]).read_bytes()
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
head="607508ec2c40b9ee8e01f0c146c70c5539444545"
runid=48045418857
jobid=147405339237
artifact=16161530456
size=1603279
digest="92ab9bb891f45401fdb1a5e7bc980a9f85ae9e47e471cbf227935a178e819e8b"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
run=read("/actions/runs/"+str(runid))
assert run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(jobid))
assert job["run_id"]==runid and job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert steps["Re-evaluate R3 terminal evidence and replay typed composition repair"]=="failure"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="skipped"
assert steps["Preserve all candidate and cache evidence"]=="success"
art=read("/actions/artifacts/"+str(artifact))
assert art["workflow_run"]["id"]==runid and art["workflow_run"]["head_sha"]==head and art["size_in_bytes"]==size and art["digest"]=="sha256:"+digest and not art["expired"]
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
(out/"R4-original.zip").write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and len(z.namelist())==7
    assert z.read("fixed-head.txt").decode().strip()==head
    for prev in ("R1-original.zip","R2-original.zip","R3-original.zip"):
        assert z.read(prev)==(out/prev).read_bytes()
    for prev in ("r1-repair-replay.json","r2-infrastructure-replay.json"):
        assert json.loads(z.read(prev))==json.loads((out/prev).read_text())
    old_pack=json.loads(z.read("fixed-pack.json"))
    assert old_pack["groups"][0]["candidates"][0]["blob"]==entry["blob"]==blob(candidate)
    old_pack["groups"][0]["candidates"][0]["path"]=entry["path"]
    assert old_pack==pack
    assert "r3-repair-replay.json" not in z.namelist() and "summary.json" not in z.namelist()
    with zipfile.ZipFile(io.BytesIO(z.read("R3-original.zip"))) as q:
        prefix="AYI/AYIR3A0/"
        response=json.loads(q.read(prefix+"mcp-observation-14.json"))["result"]
        payload=json.loads(response["content"][0]["text"])
        assert payload==response["structuredContent"]["result"] and payload["partial"] is False
        cov=json.loads(q.read(prefix+"full-source-evaluation.json"))
        before={}; after={}
        for item in payload["items"]:
            for flags,d in ((0,before),(re.DOTALL,after)):
                m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",item["message"],flags=flags)
                if m:
                    assert m[1] not in d
                    d[m[1]]=sorted(x.strip() for x in m[2].split(",") if x.strip())
        assert len(before)==28 and len(after)==30
        assert set(after)-set(before)=={ "MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_information_transport", "MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_information_exponential" }
        assert after=={r["name"]:r["axioms"] for r in cov["rows"]} and set(after)==set(pack["groups"][0]["declarations"])
receipt3=json.loads((out/"r3-repair-replay.json").read_text())
assert receipt3["all_r3_axioms"]==after and receipt3["candidate_blob"]==blob(candidate) and receipt3["candidate_sha256"]==sha(candidate)
receipt={"r4_digest":sha(raw),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"old_parser_count":len(before),"new_parser_count":len(after),"mcp_evaluation_reached":False,"missing_names":sorted(set(after)-set(before)),"r4_head":head,"r4_run":runid,"r4_job":jobid}
(out/"r4-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYI_R4_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
