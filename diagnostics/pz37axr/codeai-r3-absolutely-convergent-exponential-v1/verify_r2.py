#!/usr/bin/env python3
"""Bind exact AXR R2 terminal evidence and bounded dependent-type and absolute-sum proof repairs."""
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
    p="AXR/AXRR2/"
    src=z.read(p+"Candidate.lean")
    assert blob(src)==f["source_blob"] and sha(src)==f["source_sha256"] and len(src.splitlines())==f["lines"]
    c=z.read(p+"full-source-evaluation.json"); rr=z.read(p+"receipt.json")
    assert sha(c)==f["coverage_sha256"] and sha(rr)==f["receipt_sha256"]
    cov=json.loads(c); rec=json.loads(rr)
    expected=[p+"mcp-observation-"+str(i)+".json" for i in range(1,2)]
    assert set(n for n in z.namelist() if n.startswith(p+"mcp-observation-"))==set(expected)
    for i,n in enumerate(expected):
        m=z.read(n)
        assert sha(m)==f["mcp_sha256s"][i]
        raw=json.loads(m)["result"]
        assert json.loads(raw["content"][0]["text"])==raw["structuredContent"]["result"]
        terminal=raw["structuredContent"]["result"]
        assert terminal["success"] is False and terminal["failed_dependencies"]==[]
        assert terminal["partial"] is False and terminal["timed_out"] is False and terminal["still_elaborating_lines"] in (None,[])
    import re
    audit={}
    for item in terminal["items"]:
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",item["message"],re.S)
        if match:
            audit[match[1]]=sorted(x.strip() for x in match[2].split(",") if x.strip())
        else:
            match=re.fullmatch(r"'([^']+)' does not depend on any axioms",item["message"])
            if match: audit[match[1]]=[]
    assert audit=={r["name"]:r["axioms"] for r in cov["rows"]}
    assert json.loads(z.read("summary.json"))["mcp_calls"]==1 and json.loads(z.read("summary.json"))["records"]==[rec]
    assert cov==rec["full_source_evaluation"] and cov["complete"] and cov["terminal"] and not cov["partial"] and cov["source_sha256"]==f["source_sha256"] and cov["accounted_declarations"]==37 and cov["observed_scope"]==[1,456]
    assert rec["source_head"]==f["head"] and rec["blob"]==f["source_blob"] and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    rows=cov["rows"]
    assert [r["name"] for r in rows]==pack["groups"][0]["declarations"]
    good={r["name"]:r["axioms"] for r in rows if set(r["axioms"])<={"Classical.choice","Quot.sound","propext"} and not any(d["severity"]=="error" for d in r["diagnostics"])}
    direct={r["name"].split("p4Q2PZ37AXR_")[1] for r in rows if any(d["severity"]=="error" for d in r["diagnostics"])}
    dep={r["name"].split("p4Q2PZ37AXR_")[1] for r in rows if r["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in r["axioms"] and not any(d["severity"]=="error" for d in r["diagnostics"])}
    assert len(good)==33 and direct==set(f["direct"]) and dep==set(f["dependency"])
    assert all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in good.values())
    assert [[d["line"],d["severity"]] for d in cov["all_diagnostics"]]==f["diagnostics"]
    br=z.read("baseline-cache-receipt.json")
    assert sha(br)==f["baseline_receipt_sha256"] and json.loads(br)["runtime"]==json.loads(os.environ["AXQ_CACHE_RECEIPT"])
    # Recheck the complete nested R1 evidence and reproduce R2 from it.
    f1=f["prior_r1"]; r1zip=z.read("prior-r1-evidence.zip")
    assert len(r1zip)==f1["zip_bytes"] and sha(r1zip)==f1["zip_sha256"]
    prior_bytes=z.read("prior-r1-terminal-failure.json")
    assert sha(prior_bytes)==f["prior_r1_replay_sha256"]
    prior=json.loads(prior_bytes)
    assert prior["fixed"]==f1 and prior["status"]=="SUCCESS" and prior["new_blob"]==f["source_blob"]
    with zipfile.ZipFile(io.BytesIO(r1zip)) as z1:
        assert z1.testzip() is None and len(z1.namelist())==f1["entries"]
        p1="AXR/AXRR1/"
        src1=z1.read(p1+"Candidate.lean")
        assert blob(src1)==f1["source_blob"] and sha(src1)==f1["source_sha256"] and len(src1.splitlines())==f1["lines"]
        assert src1==z.read("prior-r1-candidate.lean.txt")
        c1=z1.read(p1+"full-source-evaluation.json"); rr1=z1.read(p1+"receipt.json"); m1=z1.read(p1+"mcp-observation-1.json")
        assert sha(c1)==f1["coverage_sha256"] and sha(rr1)==f1["receipt_sha256"] and sha(m1)==f1["mcp_sha256s"][0]
        cv1=json.loads(c1); rc1=json.loads(rr1); raw1=json.loads(m1)["result"]; t1=raw1["structuredContent"]["result"]
        assert json.loads(raw1["content"][0]["text"])==t1 and not t1["partial"] and not t1["timed_out"] and not t1["success"]
        assert cv1==rc1["full_source_evaluation"] and cv1["complete"] and cv1["terminal"] and cv1["accounted_declarations"]==37
        audit1={}
        for item in t1["items"]:
            m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",item["message"],re.S)
            if m: audit1[m[1]]=sorted(x.strip() for x in m[2].split(",") if x.strip())
            else:
                m=re.fullmatch(r"'([^']+)' does not depend on any axioms",item["message"])
                if m: audit1[m[1]]=[]
        assert audit1=={r["name"]:r["axioms"] for r in cv1["rows"]}
        good1={name:ax for name,ax in audit1.items() if set(ax)<={"Classical.choice","Quot.sound","propext"}}
        assert len(good1)==22 and good1==prior["good_axioms"] and all(good.get(name)==ax for name,ax in good1.items())
        patched1=src1
        for repair in f1["exact_repairs"]:
            before,after=repair["old"].encode(),repair["new"].encode()
            assert patched1.count(before)==1
            patched1=patched1.replace(before,after,1)
        assert patched1==src
    entry=pack["groups"][0]["candidates"][0]; new=Path(entry["path"]).read_bytes()
    patched=src
    for r in f["exact_repairs"]:
        old=r["old"].encode(); replacement=r["new"].encode()
        assert patched.count(old)==1
        patched=patched.replace(old,replacement,1)
    assert patched==new and blob(new)==entry["blob"] and len(new.splitlines())==460
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
(out/"prior-r2-candidate.lean.txt").write_bytes(src)
(out/"prior-r2-evidence.zip").write_bytes(data)
(out/"prior-r1-evidence.zip").write_bytes(r1zip)
(out/"prior-r2-terminal-failure.json").write_text(json.dumps({"fixed":f,"good_axioms":good,"status":"SUCCESS","new_blob":blob(new),"new_sha256":sha(new)},indent=2,sort_keys=True)+"\n")
print("AXR_R2_TERMINAL_EVIDENCE_SUCCESS",len(good),len(direct),len(dep),flush=True)
