#!/usr/bin/env python3
"""Bind the saved R2 full-source terminal observation to R3, without replay."""
import hashlib, io, json, os, urllib.request, urllib.error, zipfile
from pathlib import Path
def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)
def digest(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["codeai_repair"]["prior_r2_terminal_failure"]
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
def request(path):
    return urllib.request.Request(root+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
def read(path):
    with urllib.request.urlopen(request(path),timeout=30) as response:
        return json.load(response)
run=read("/actions/runs/"+str(f["run"]))
require(run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure","R2 run binding")
jobs=read("/actions/runs/"+str(f["run"])+"/jobs")["jobs"]
require(any(j["id"]==f["job"] and j["conclusion"]=="failure" for j in jobs),"R2 job binding")
arts=read("/actions/runs/"+str(f["run"])+"/artifacts")["artifacts"]
a=next(a for a in arts if a["id"]==f["artifact"])
require(not a["expired"] and a["size_in_bytes"]==f["zip_bytes"] and a["digest"]=="sha256:"+f["zip_sha256"] and a["workflow_run"]["head_sha"]==f["head"],"R2 artifact binding")
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(request("/actions/artifacts/"+str(f["artifact"])+"/zip"),timeout=30)
    raise RuntimeError("expected redirect")
except urllib.error.HTTPError as e:
    require(e.code in (301,302,303,307,308),"archive redirect")
    location=e.headers["Location"]
require(location.startswith("https://"),"archive HTTPS")
with urllib.request.urlopen(location,timeout=60) as response:
    data=response.read(f["zip_bytes"]+1)
require(len(data)==f["zip_bytes"] and digest(data)==f["zip_sha256"],"R2 ZIP bytes")
with zipfile.ZipFile(io.BytesIO(data)) as z:
    require(z.testzip() is None and len(z.namelist())==f["entries"],"R2 CRC/inventory")
    p="AXI/AXIR2/"
    src=z.read(p+"Candidate.lean")
    require(blob(src)==f["source_blob"] and digest(src)==f["source_sha256"] and len(src.splitlines())==f["lines"] and src==z.read("initial-synthesis/GeneratedHelper.lean.txt"),"R2 source binding")
    c=z.read(p+"full-source-evaluation.json"); m=z.read(p+"mcp-observation-1.json"); rr=z.read(p+"receipt.json")
    require(digest(c)==f["coverage_sha256"] and digest(m)==f["mcp_sha256"] and digest(rr)==f["receipt_sha256"],"R2 evidence digest mismatch")
    cov=json.loads(c); raw=json.loads(m)["result"]; rec=json.loads(rr)
    require(json.loads(raw["content"][0]["text"])==raw["structuredContent"]["result"],"raw MCP mismatch")
    terminal=raw["structuredContent"]["result"]
    require(terminal["partial"] is False and terminal["timed_out"] is False and terminal["success"] is True,"R2 terminal MCP response differs")
    require(not any(n.startswith(p+"mcp-observation-") and n!=p+"mcp-observation-1.json" for n in z.namelist()),"unexpected MCP response inventory")
    require(cov==rec["full_source_evaluation"] and cov["complete"] and cov["terminal"] and not cov["partial"] and cov["source_sha256"]==f["source_sha256"] and cov["accounted_declarations"]==23 and cov["observed_scope"]==[1,f["lines"]],"R2 terminal coverage mismatch")
    require(rec["source_head"]==f["head"] and rec["blob"]==f["source_blob"] and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"],"R2 receipt binding")
    rows=cov["rows"]
    require([r["name"] for r in rows]==pack["groups"][0]["declarations"],"R2 declaration inventory")
    good={r["name"]:r["axioms"] for r in rows if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    direct={r["name"].split("p4Q2PZ37AXI_")[1] for r in rows if r["status"]=="DIAGNOSTIC_PRESENT" and r["diagnostics"]}
    dependency={r["name"].split("p4Q2PZ37AXI_")[1] for r in rows if r["status"]=="AXIOM_OBSTRUCTION" and not r["diagnostics"]}
    require(len(good)==f["good"] and direct==set(f["direct"]) and dependency==set(f["dependency"]),"R2 classification differs")
    require(all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in good.values()),"R2 axiom inventory")
    require([(d["line"],d["severity"]) for d in cov["all_diagnostics"]]==[(318,"warning")],"R2 terminal diagnostic inventory")
    require(cov["all_diagnostics"][0]["message"].startswith("'push_cast' tactic does nothing"),"R2 exact warning")
    require(all(r["status"] in ("AXIOM_OBSERVED_STANDARD_ONLY","DIAGNOSTIC_PRESENT") for r in rows),"R2 row status differs")
    all_observed={r["name"]:r["axioms"] for r in rows}
    require(len(all_observed)==f["observed_standard_only"] and all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in all_observed.values()),"R2 complete standard-only axiom sets differ")
    prior_bytes=z.read("prior-terminal-failure.json")
    require(digest(prior_bytes)==f["prior_receipt_sha256"],"R2 preserved R1 receipt digest")
    observed=json.loads((Path(os.environ["RUNNER_TEMP"])/"warm-evidence/prior-terminal-failure.json").read_text())
    require(json.loads(prior_bytes)==observed and all(good.get(n)==ax for n,ax in observed["good_axioms"].items()),"R1/R2 success sets differ")
    require(z.read("prior-r1-candidate.lean.txt")==(Path(os.environ["RUNNER_TEMP"])/"warm-evidence/prior-r1-candidate.lean.txt").read_bytes(),"R2 preserved R1 source differs")
    exact=z.read("prior-r1-candidate.lean.txt").decode()
    for patch in pack["codeai_repair"]["exact_repairs"]:
        require(exact.count(patch["old"])==1,"R1/R2 exact repair anchor differs")
        exact=exact.replace(patch["old"],patch["new"],1)
    require(exact.encode()==src,"R1/R2 exact repair scope differs")
    hold=Path(__file__).resolve().parent/"r2-infrastructure-hold.json"
    require(blob(hold.read_bytes())==f["infrastructure_receipt_blob"],"R2 pre-Lean hold receipt differs")
    hold_record=json.loads(hold.read_text())
    require(hold_record["candidate_blob"]==f["source_blob"] and hold_record["candidate_lean_evaluated"] is False,"R2 pre-Lean hold binding differs")
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
(out/"prior-r2-candidate.lean.txt").write_bytes(src)
(out/"prior-r2-terminal-failure.json").write_text(json.dumps({"fixed":f,"good_axioms":good,"all_observed_axioms":all_observed,"status":"SUCCESS"},indent=2,sort_keys=True)+"\n")
print("AXI_R2_TERMINAL_EVIDENCE_SUCCESS",len(good),len(direct),len(dependency),flush=True)
