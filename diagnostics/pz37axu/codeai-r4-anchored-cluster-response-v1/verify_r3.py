#!/usr/bin/env python3
"""Re-observe and bind the entire terminal R3 archive before any new repair."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["prior_r3_terminal"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
api=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
def request(path):
    return urllib.request.Request(api+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
def read(path):
    with urllib.request.urlopen(request(path),timeout=30) as r: return json.load(r)
run=read("/actions/runs/"+str(f["run"]))
assert run["id"]==f["run"] and run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(f["job"]))
assert job["run_id"]==f["run"] and job["conclusion"]=="failure"
arts=read("/actions/runs/"+str(f["run"])+"/artifacts")["artifacts"]
a=next(a for a in arts if a["id"]==f["artifact"])
assert not a["expired"] and a["size_in_bytes"]==f["zip_bytes"] and a["digest"]=="sha256:"+f["zip_sha256"] and a["workflow_run"]["head_sha"]==f["head"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(request("/actions/artifacts/"+str(f["artifact"])+"/zip"),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as err:
    assert err.code in (301,302,303,307,308)
    location=err.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as res: data=res.read(f["zip_bytes"]+1)
assert len(data)==f["zip_bytes"] and sha(data)==f["zip_sha256"]
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert z.testzip() is None and len(z.namelist())==f["entries"]
    p="AXU/AXUR3/"
    src=z.read(p+"Candidate.lean")
    assert blob(src)==f["source_blob"] and sha(src)==f["source_sha256"] and len(src.splitlines())==f["source_lines"]
    seed=pack["groups"][0]["candidates"][0]
    assert Path(seed["path"]).read_bytes()==src and seed["blob"]==blob(src)
    c=z.read(p+"full-source-evaluation.json"); rr=z.read(p+"receipt.json"); m=z.read(p+"mcp-observation-1.json")
    assert sha(c)==f["coverage_sha256"] and sha(rr)==f["receipt_sha256"] and sha(m)==f["mcp_sha256"]
    cov=json.loads(c); rec=json.loads(rr)
    raw=json.loads(m)["result"]; terminal=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==terminal
    assert terminal["success"] is False and terminal["partial"] is False and terminal["timed_out"] is False
    assert terminal["failed_dependencies"]==[] and terminal["still_elaborating_lines"] in (None,[])
    assert cov==rec["full_source_evaluation"] and cov["complete"] and cov["terminal"] and not cov["partial"]
    assert cov["source_sha256"]==sha(src) and cov["accounted_declarations"]==42 and cov["observed_scope"]==[1,561]
    assert rec["source_head"]==f["head"] and rec["blob"]==blob(src) and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    assert json.loads(z.read("summary.json"))["records"]==[rec]
    assert [[d["line"],d["severity"]] for d in cov["all_diagnostics"]]==f["diagnostics"]
    audit={}
    for item in terminal["items"]:
        msg=item["message"]
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",msg,re.S)
        if match: audit[match[1]]=sorted(x.strip() for x in match[2].split(",") if x.strip())
        else:
            match=re.fullmatch(r"'([^']+)' does not depend on any axioms",msg)
            if match: audit[match[1]]=[]
    rows=cov["rows"]
    assert [r["name"] for r in rows]==pack["groups"][0]["declarations"] and audit=={r["name"]:r["axioms"] for r in rows}
    good={r["name"]:r["axioms"] for r in rows if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    direct={r["name"] for r in rows if any(d["severity"]=="error" for d in r["diagnostics"])}
    dep={r["name"].split("p4Q2PZ37AXU_")[1] for r in rows if r["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in r["axioms"] and not any(d["severity"]=="error" for d in r["diagnostics"])}
    assert len(good)==f["good"] and direct=={f["obstruction"]} and dep==set(f["dependencies"])
    assert all(set(a)<={"Classical.choice","Quot.sound","propext"} for a in good.values())
    prior=json.loads((out/"prior-r1-terminal-failure.json").read_text())
    assert prior==json.loads(z.read("prior-r1-terminal-failure.json")) and prior["status"]=="SUCCESS" and len(prior["good_axioms"])==27
    assert all(good.get(n)==a for n,a in prior["good_axioms"].items())
    assert sha(z.read("prior-r1-evidence.zip"))==f["prior_r1_sha256"] and z.read("prior-r1-evidence.zip")== (out/"prior-r1-evidence.zip").read_bytes()
    assert z.read("prior-r2-infrastructure.json")== (out/"prior-r2-infrastructure.json").read_bytes()
    assert json.loads(z.read("baseline-cache-receipt.json"))["runtime"]==json.loads(os.environ["AXT_CACHE_RECEIPT"])
(out/"prior-r3-evidence.zip").write_bytes(data)
(out/"prior-r3-terminal.json").write_text(json.dumps({"status":"SUCCESS","good_axioms":good,"receipt":rec,"source_sha256":sha(src),"source_blob":blob(src)},sort_keys=True,indent=2)+"\n")
print("AXU_R3_TERMINAL_REOBSERVED",len(good),len(direct),len(dep),flush=True)
