#!/usr/bin/env python3
"""Reobserve all R1 candidates and exact structural repair replay."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["prior_terminal_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence";out.mkdir(parents=True,exist_ok=True)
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
(out/"prior-r1-evidence.zip").write_bytes(data)
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert z.testzip() is None and len(z.namelist())==f["entries"]
    ss=z.read("summary.json"); assert sha(ss)==f["summary_sha256"]
    summary=json.loads(ss)
    assert summary["head"]==f["head"] and summary["mcp_calls"]==f["mcp_calls"] and not summary["winners"]
    assert len(summary["records"])==f["candidates"] and summary["internal_loop_obstruction"]=="HOLD: evaluation budget exhausted"
    assert sha(z.read("fixed-pack.json"))==f["fixed_pack_sha256"] and sha(z.read("baseline-cache-receipt.json"))==f["baseline_receipt_sha256"]
    assert json.loads(z.read("baseline-cache-receipt.json"))["runtime"]==json.loads(os.environ["AXV_CACHE_RECEIPT"])
    observed={};maps=[];diagnostic_signatures=[]
    for rec in summary["records"]:
        p="AXW/"+rec["candidate"]+"/"
        src=z.read(p+"Candidate.lean")
        assert sha(src)==rec["sha256"] and blob(src)==rec["blob"] and rec["source_head"]==f["head"]
        assert not rec["direct_called"] and rec["failure_stage"]=="real_lean_mcp"
        cov=json.loads(z.read(p+"full-source-evaluation.json"))
        assert cov==rec["full_source_evaluation"]==json.loads(z.read(p+"receipt.json"))["full_source_evaluation"]
        assert cov["complete"] and cov["terminal"] and not cov["partial"] and cov["source_sha256"]==sha(src)
        assert cov["accounted_declarations"]==20 and cov["observed_scope"]==[1,len(src.splitlines())]
        x=json.loads(z.read(p+"mcp-observation-1.json"))["result"];t=x["structuredContent"]["result"]
        assert json.loads(x["content"][0]["text"])==t and not t["success"] and not t["partial"] and not t["timed_out"] and not t["failed_dependencies"]
        audit={}
        for item in t["items"]:
            m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",item["message"],re.S)
            if m: audit[m[1]]=sorted(v.strip() for v in m[2].split(",") if v.strip())
            else:
                m=re.fullmatch(r"'([^']+)' does not depend on any axioms",item["message"])
                if m: audit[m[1]]=[]
        rows=cov["rows"]; short=lambda r:r["name"].split("AXW_")[1]
        assert [r["name"] for r in rows]==pack["groups"][0]["declarations"]
        assert audit=={r["name"]:r["axioms"] for r in rows} and len(audit)==20
        good={r["name"]:r["axioms"] for r in rows if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
        warned={r["name"]:r["axioms"] for r in rows if r["status"]=="DIAGNOSTIC_PRESENT"}
        assert len(good)==f["clean"] and len(warned)==f["warned"]
        assert {short(r) for r in rows if any(d["severity"]=="error" for d in r["diagnostics"])}==set(f["direct"])
        assert {short(r) for r in rows if r["status"]=="AXIOM_OBSTRUCTION" and not r["diagnostics"]}==set(f["dependencies"])
        maps.append({**good,**warned})
        assert all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in maps[-1].values())
        diagnostic_signatures.append(sorted((d["line"],d["severity"],d["message"].splitlines()[0]) for d in cov["all_diagnostics"]))
        observed[sha(src)]=src
    assert all(m==maps[0] for m in maps)
    assert all(m==diagnostic_signatures[0] for m in diagnostic_signatures)
    assert len(observed)==12
    transitions=summary["internal_repair_transitions"]
    assert len(transitions)==12
    for t in transitions[1:]:
        rule=t["patch"];src=observed[t["prior_sha256"]];old=rule["old_text"].encode()
        assert sha(src)==rule["expected_sha256"] and src.count(old)==1
        new=src.replace(old,rule["new_text"].encode(),1)
        assert new==observed[t["new_sha256"]] and blob(new)==t["new_blob"]
    probes=0
    for name in z.namelist():
        if name.endswith("/goal.json") or name.endswith("/trials.json"):
            x=json.loads(z.read(name))["result"]
            assert json.loads(x["content"][0]["text"])==x["structuredContent"]
            probes+=1
    assert probes==f["probe_count"]
    seed=observed[f["source_sha256"]]
    assert blob(seed)==f["source_blob"] and len(seed.splitlines())==f["source_lines"]
    new=seed
    for e in f["exact_repairs"]:
        old=e["old"].encode();assert new.count(old)==e["count"];new=new.replace(old,e["new"].encode())
    c=pack["groups"][0]["candidates"][0]
    assert new==Path(c["path"]).read_bytes() and blob(new)==c["blob"] and len(new.splitlines())==f["new_lines"]
(out/"prior-r1-terminal.json").write_text(json.dumps({"status":"SUCCESS","preserve_axioms":maps[0],"new_blob":blob(new),"new_sha256":sha(new),"prior_candidates":12,"prior_axiom_audit":240,"probe_count":probes},sort_keys=True,indent=2)+"\n")
print("AXW_R1_TERMINAL_REOBSERVED",12,240,len(maps[0]),probes,flush=True)
