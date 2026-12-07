#!/usr/bin/env python3
"""Audit all R3 candidates, full source plans, raw MCP and exact predecessor lineage."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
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
(out/"prior-r3-evidence.zip").write_bytes(data)
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert z.testzip() is None and len(z.namelist())==f["entries"]
    ss=z.read("summary.json"); assert sha(ss)==f["summary_sha256"]
    summary=json.loads(ss)
    assert summary["head"]==f["head"] and summary["mcp_calls"]==3 and not summary["winners"] and len(summary["records"])==3
    assert summary["internal_loop_obstruction"]=="HOLD: bounded repair routes exhausted"
    ts=z.read("internal-transitions.json")
    assert sha(ts)==f["transitions_sha256"] and json.loads(ts)==summary["internal_repair_transitions"]
    assert sha(z.read("fixed-pack.json"))==f["source_pack_sha256"]
    assert z.read("prior-r1-evidence.zip")== (out/"prior-r1-evidence.zip").read_bytes()
    assert z.read("prior-r2-evidence.zip")== (out/"prior-r2-evidence.zip").read_bytes()
    assert json.loads(z.read("prior-r1-terminal.json"))==json.loads((out/"prior-r1-terminal.json").read_text())
    p2=json.loads((out/"prior-r2-terminal.json").read_text())
    assert p2==json.loads(z.read("prior-r2-terminal.json")) and p2["status"]=="SUCCESS" and len(p2["good_axioms"])==17
    assert json.loads(z.read("baseline-cache-receipt.json"))["runtime"]==json.loads(os.environ["AXV_CACHE_RECEIPT"])
    seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert sha(seed)==pack["prior_r2_terminal"]["source_sha256"]
    sources=out/"prior-r3-sources";sources.mkdir(exist_ok=False)
    maps=[];records=[]
    for fixed,rec,tr in zip(f["candidates"],summary["records"],summary["internal_repair_transitions"]):
        cid=fixed["cid"];p="AXW/"+cid+"/";src=z.read(p+"Candidate.lean")
        assert rec["candidate"]==cid==tr["candidate"] and rec["source_head"]==f["head"]
        assert sha(src)==fixed["sha256"]==rec["sha256"] and blob(src)==fixed["blob"]==rec["blob"] and len(src.splitlines())==fixed["lines"]
        assert rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
        c=z.read(p+"full-source-evaluation.json"); rr=z.read(p+"receipt.json"); m=z.read(p+"mcp-observation-1.json")
        assert sha(c)==fixed["coverage_sha256"] and sha(rr)==fixed["receipt_sha256"] and sha(m)==fixed["mcp_sha256"]
        cov=json.loads(c); assert json.loads(rr)==rec and cov==rec["full_source_evaluation"]
        assert cov["complete"] and cov["terminal"] and not cov["partial"] and cov["source_sha256"]==sha(src)
        assert cov["accounted_declarations"]==20 and cov["observed_scope"]==[1,fixed["lines"]]
        x=json.loads(m)["result"];t=x["structuredContent"]["result"]
        assert json.loads(x["content"][0]["text"])==t and t["success"] is True and t["partial"] is False and t["timed_out"] is False
        assert t["failed_dependencies"]==[] and t["still_elaborating_lines"] in (None,[])
        diagnostics=cov["all_diagnostics"]
        assert len(diagnostics)==2 and all(d["severity"]=="warning" and d["line"]==fixed["warning_line"] for d in diagnostics)
        assert sorted(d["message"].splitlines()[0] for d in diagnostics)==sorted(f["repair"]["messages"])
        audit={}
        for item in t["items"]:
            match=re.fullmatch(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",item["message"],re.S)
            if match: audit[match[1]]=sorted(v.strip() for v in match[2].split(",") if v.strip())
            else:
                match=re.fullmatch(r"'([^']+)' does not depend on any axioms",item["message"])
                if match: audit[match[1]]=[]
        rows=cov["rows"]
        assert [r["name"] for r in rows]==pack["groups"][0]["declarations"] and audit=={r["name"]:r["axioms"] for r in rows} and len(audit)==20
        assert all(set(a)<={"Classical.choice","Quot.sound","propext"} for a in audit.values())
        assert all(audit.get(k)==v for k,v in p2["good_axioms"].items())
        assert sum(r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for r in rows)==19
        assert [r["name"] for r in rows if r["status"]=="DIAGNOSTIC_PRESENT"]==[f["repair"]["warning_decl"]]
        assert len([r for r in rows if r["diagnostics"]])==1
        plan_raw=z.read("internal-repair/"+cid+"/whole-source-repair-plan.json")
        assert sha(plan_raw)==fixed["plan_sha256"]
        plan=json.loads(plan_raw)
        assert plan["source_sha256"]==sha(src) and plan["rows"]==rows and plan["scope"]==cov["observed_scope"] and plan["all_diagnostics"]==diagnostics
        assert plan["classifications"]=={r["name"]:("warning" if r["diagnostics"] else "clean") for r in rows}
        assert plan["protected_axioms"]==audit and plan["repair_order"]=="all rows classified before generation"
        patch=tr["patch"];old=patch["old_text"].encode()
        assert tr["prior_sha256"]==sha(seed)==patch["expected_sha256"] and seed.count(old)==1
        assert seed.replace(old,patch["new_text"].encode(),1)==src and tr["new_sha256"]==sha(src)
        assert src.count(f["repair"]["old"].encode())==1 and src.splitlines(keepends=True)[fixed["warning_line"]-1]==f["repair"]["old"].encode()
        (sources/(cid+".lean.txt")).write_bytes(src)
        maps.append(audit);records.append(rec)
    assert all(a==maps[0] for a in maps)
(out/"prior-r3-terminal.json").write_text(json.dumps({"status":"SUCCESS","preserve_axioms":maps[0],"records":records,"source_hashes":[r["sha256"] for r in records],"all_standard":20,"clean":19,"warnings":2},sort_keys=True,indent=2)+"\n")
print("AXW_R3_TERMINAL_REOBSERVED",3,60,20,19,2,flush=True)
