#!/usr/bin/env python3
"""Bind exact AXO R1 terminal evidence and three typed repairs."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["prior_terminal_failure"]
api=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
def req(path):
    return urllib.request.Request(api+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
def read(path):
    with urllib.request.urlopen(req(path),timeout=30) as r: return json.load(r)
run=read("/actions/runs/"+str(f["run"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(f["job"]))
assert job["run_id"]==f["run"] and job["conclusion"]=="failure"
arts=read("/actions/runs/"+str(f["run"])+"/artifacts")["artifacts"]
a=next(x for x in arts if x["id"]==f["artifact"])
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
assert len(data)==f["zip_bytes"] and sha(data)==f["zip_sha256"]
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert z.testzip() is None and len(z.namelist())==f["entries"]
    p="AXO/AXOR1/"
    src=z.read(p+"Candidate.lean")
    assert blob(src)==f["source_blob"] and sha(src)==f["source_sha256"] and len(src.splitlines())==f["lines"]
    c=z.read(p+"full-source-evaluation.json"); m=z.read(p+"mcp-observation-1.json"); rr=z.read(p+"receipt.json")
    assert sha(c)==f["coverage_sha256"] and sha(m)==f["mcp_sha256"] and sha(rr)==f["receipt_sha256"]
    cov=json.loads(c); raw=json.loads(m)["result"]; rec=json.loads(rr)
    assert json.loads(raw["content"][0]["text"])==raw["structuredContent"]["result"]
    terminal=raw["structuredContent"]["result"]
    assert terminal["partial"] is False and terminal["timed_out"] is False and terminal["success"] is False and terminal["still_elaborating_lines"] in (None,[]) and terminal["failed_dependencies"]==[]
    assert not any(n.startswith(p+"mcp-observation-") and n!=p+"mcp-observation-1.json" for n in z.namelist())
    assert cov==rec["full_source_evaluation"] and cov["complete"] and cov["terminal"] and not cov["partial"] and cov["source_sha256"]==f["source_sha256"] and cov["accounted_declarations"]==27 and cov["observed_scope"]==[1,288]
    assert rec["source_head"]==f["head"] and rec["blob"]==f["source_blob"] and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    rows=cov["rows"]
    assert [r["name"] for r in rows]==pack["groups"][0]["declarations"]
    good={r["name"]:r["axioms"] for r in rows if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    direct={r["name"].split("p4Q2PZ37AXO_")[1] for r in rows if any(d["severity"]=="error" for d in r["diagnostics"])}
    dep={r["name"].split("p4Q2PZ37AXO_")[1] for r in rows if r["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in r["axioms"] and not r["diagnostics"]}
    assert len(good)==21 and direct==set(f["direct"]) and dep==set(f["dependency"])
    assert all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in good.values())
    assert [(d["line"],d["severity"]) for d in cov["all_diagnostics"]]==[(113,"error"),(170,"error"),(170,"error"),(171,"error"),(208,"error"),(211,"error"),(226,"error")]
    br=z.read("baseline-cache-receipt.json")
    assert sha(br)==f["baseline_receipt_sha256"] and json.loads(br)["runtime"]==json.loads(os.environ["AXN_CACHE_RECEIPT"])
    entry=pack["groups"][0]["candidates"][0]; new=Path(entry["path"]).read_bytes()
    patched=src
    for r in f["exact_repairs"]:
        old=r["old"].encode(); replacement=r["new"].encode()
        assert patched.count(old)==1
        patched=patched.replace(old,replacement,1)
    assert patched==new and blob(new)==entry["blob"] and len(new.splitlines())==290
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
(out/"prior-r1-candidate.lean.txt").write_bytes(src)
(out/"prior-r1-terminal-failure.json").write_text(json.dumps({"fixed":f,"good_axioms":good,"status":"SUCCESS","new_blob":blob(new),"new_sha256":sha(new)},indent=2,sort_keys=True)+"\n")
print("AXO_R1_TERMINAL_EVIDENCE_SUCCESS",len(good),len(direct),len(dep),flush=True)
