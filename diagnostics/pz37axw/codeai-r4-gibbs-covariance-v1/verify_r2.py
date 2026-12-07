#!/usr/bin/env python3
"""Verify complete R2 and its exact R1 lineage, not just the first error."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["prior_r2_terminal"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
api=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
def request(path):
    return urllib.request.Request(api+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
def read(path):
    with urllib.request.urlopen(request(path),timeout=30) as res: return json.load(res)
run=read("/actions/runs/"+str(f["run"]))
assert run["id"]==f["run"] and run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(f["job"]))
assert job["run_id"]==f["run"] and job["conclusion"]=="failure"
a=next(x for x in read("/actions/runs/"+str(f["run"])+"/artifacts")["artifacts"] if x["id"]==f["artifact"])
assert not a["expired"] and a["size_in_bytes"]==f["zip_bytes"] and a["digest"]=="sha256:"+f["zip_sha256"] and a["workflow_run"]["head_sha"]==f["head"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(request("/actions/artifacts/"+str(f["artifact"])+"/zip"),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as res: data=res.read(f["zip_bytes"]+1)
assert len(data)==f["zip_bytes"] and sha(data)==f["zip_sha256"]
(out/"prior-r2-evidence.zip").write_bytes(data)
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert z.testzip() is None and len(z.namelist())==f["entries"]
    p="AXW/AXWR2A0/"
    src=z.read(p+"Candidate.lean")
    seed=pack["groups"][0]["candidates"][0]
    assert src==Path(seed["path"]).read_bytes() and blob(src)==seed["blob"]==f["source_blob"] and sha(src)==f["source_sha256"]
    assert len(src.splitlines())==f["source_lines"]
    c=z.read(p+"full-source-evaluation.json"); rr=z.read(p+"receipt.json"); m=z.read(p+"mcp-observation-1.json")
    assert sha(c)==f["coverage_sha256"] and sha(rr)==f["receipt_sha256"] and sha(m)==f["mcp_sha256"]
    cov=json.loads(c); rec=json.loads(rr)
    raw=json.loads(m)["result"]; terminal=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==terminal
    assert terminal["success"] is False and terminal["partial"] is False and terminal["timed_out"] is False and terminal["failed_dependencies"]==[] and terminal["still_elaborating_lines"] in (None,[])
    assert cov==rec["full_source_evaluation"] and cov["complete"] and cov["terminal"] and not cov["partial"]
    assert cov["source_sha256"]==sha(src) and cov["accounted_declarations"]==20 and cov["observed_scope"]==[1,347]
    assert rec["source_head"]==f["head"] and rec["blob"]==blob(src) and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    ss=z.read("summary.json"); summary=json.loads(ss)
    assert sha(ss)==f["summary_sha256"] and summary["records"]==[rec] and summary["mcp_calls"]==1 and not summary["winners"]
    assert summary["internal_loop_obstruction"]=="HOLD: bounded repair routes exhausted"
    assert sha(z.read("fixed-pack.json"))==f["fixed_pack_sha256"]
    assert sha(z.read("internal-obstruction.json"))==f["obstruction_sha256"]
    assert sha(z.read("internal-repair/AXWR2A0/source-bound-errors.json"))==f["source_errors_sha256"]
    assert json.loads(z.read("baseline-cache-receipt.json"))["runtime"]==json.loads(os.environ["AXV_CACHE_RECEIPT"])
    assert [[d["line"],d["severity"]] for d in cov["all_diagnostics"]]==f["diagnostics"]
    assert f["repair"]["expected_diagnostic"] in cov["all_diagnostics"][0]["message"]
    audit={}
    for item in terminal["items"]:
        msg=item["message"]
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",msg,re.S)
        if match: audit[match[1]]=sorted(x.strip() for x in match[2].split(",") if x.strip())
        else:
            match=re.fullmatch(r"'([^']+)' does not depend on any axioms",msg)
            if match: audit[match[1]]=[]
    rows=cov["rows"]
    assert [r["name"] for r in rows]==pack["groups"][0]["declarations"]
    assert audit=={r["name"]:r["axioms"] for r in rows} and len(audit)==20
    good={r["name"]:r["axioms"] for r in rows if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    direct={r["name"] for r in rows if any(d["severity"]=="error" for d in r["diagnostics"])}
    dep={r["name"].split("AXW_")[1] for r in rows if r["status"]=="AXIOM_OBSTRUCTION" and not r["diagnostics"]}
    assert len(good)==f["clean"] and direct=={f["direct"]} and dep==set(f["dependencies"])
    assert all(set(ax)<={"Classical.choice","Quot.sound","propext"} for ax in good.values())
    p1=json.loads((out/"prior-r1-terminal.json").read_text())
    assert p1==json.loads(z.read("prior-r1-terminal.json")) and p1["status"]=="SUCCESS" and len(p1["preserve_axioms"])==15
    assert all(good.get(k)==a for k,a in p1["preserve_axioms"].items())
    assert z.read("prior-r1-evidence.zip")== (out/"prior-r1-evidence.zip").read_bytes()
    assert src.decode().count(f["repair"]["old"])==1
(out/"prior-r2-terminal.json").write_text(json.dumps({"status":"SUCCESS","source_sha256":sha(src),"source_blob":blob(src),"receipt":rec,"good_axioms":good,"direct":sorted(direct),"dependencies":sorted(dep),"full_source_read":True},sort_keys=True,indent=2)+"\n")
print("AXW_R2_TERMINAL_REOBSERVED",len(good),len(direct),len(dep),len(audit),flush=True)
