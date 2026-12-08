#!/usr/bin/env python3
"""Replay R2 terminal evidence and its complete nested R1 lineage before R3."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
from collections import Counter
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
pack=json.loads(Path(os.environ["PACK"]).read_text())
p=pack["prior_r2"];p1=pack["prior_terminal"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def get(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
run=get("/actions/runs/"+str(p["run"]))
assert run["id"]==p["run"] and run["head_sha"]==p["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=next(j for j in get("/actions/runs/"+str(p["run"])+"/jobs")["jobs"] if j["id"]==p["job"])
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert job["conclusion"]=="failure" and steps["Preserve all candidate and cache evidence"]=="success"
assert steps["Reobserve all three R1 terminal evaluations and bounded warning repair"]=="success"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
art=get("/actions/artifacts/"+str(p["artifact"]))
assert art["id"]==p["artifact"] and art["workflow_run"]["id"]==p["run"] and art["workflow_run"]["head_sha"]==p["head"]
assert art["size_in_bytes"]==p["zip_bytes"] and art["digest"]=="sha256:"+p["zip_sha256"] and not art["expired"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
req=urllib.request.Request(root+"/actions/artifacts/"+str(p["artifact"])+"/zip",headers=headers)
try:
    urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://") and 0<p["zip_bytes"]<=10000000
with urllib.request.urlopen(location,timeout=60) as r:
    raw=r.read(p["zip_bytes"]+1)
assert len(raw)==p["zip_bytes"] and sha(raw)==p["zip_sha256"]
(out/"prior-r2.zip").write_bytes(raw)
std={"Classical.choice","Quot.sound","propext"}
decl=pack["groups"][0]["declarations"]
assert len(decl)==17
def read(z,name,digest):
    b=z.read(name);assert sha(b)==digest,name
    return json.loads(b)
def check_candidate(z,cid,pin,nlines,expected_diags):
    prefix="AYD/"+cid+"/"
    source=z.read(prefix+"Candidate.lean")
    assert blob(source)==pin.get("blob",pin.get("source_blob")) and sha(source)==pin["source_sha256"] and len(source.splitlines())==nlines
    result=read(z,prefix+"mcp-observation-1.json",pin["raw_mcp_sha256"])["result"]
    body=json.loads(result["content"][0]["text"])
    assert result["isError"] is False and body==result["structuredContent"]["result"]
    assert body["partial"] is False and body["timed_out"] is False and body["still_elaborating_lines"] in (None,[]) and body["failed_dependencies"]==[]
    maps={}
    for item in body["items"]:
        for name,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",item["message"]):
            assert name not in maps
            maps[name]=sorted({x.strip() for x in ax.split(",") if x.strip()})
    cov=read(z,prefix+"full-source-evaluation.json",pin["coverage_sha256"])
    rec=read(z,prefix+"receipt.json",pin["receipt_sha256"])
    plan=read(z,"internal-repair/"+cid+"/whole-source-repair-plan.json",pin["plan_sha256"])
    assert set(maps)==set(decl) and maps=={r["name"]:r["axioms"] for r in cov["rows"]}
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,nlines] and cov["accounted_declarations"]==17 and cov["source_sha256"]==sha(source)
    assert rec["full_source_evaluation"]==cov and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False and rec["mcp_gate"]=="HOLD"
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["source_sha256"]==sha(source)
    diags=[dict(x,origin="real_lean_mcp") for x in body["items"] if x["severity"] in ("error","warning")]
    assert diags==cov["all_diagnostics"] and [[d["line"],d["severity"]] for d in diags]==expected_diags
    return source,maps,rec,plan,diags
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and len(z.namelist())==p["entries"] and len(set(z.namelist()))==p["entries"]
    assert z.read("fixed-head.txt").decode().strip()==p["head"]
    oldpack=read(z,"fixed-pack.json",p["pack_sha256"])
    compare=json.loads(json.dumps(pack));del compare["prior_r2"]
    compare["groups"][0]["candidates"]=oldpack["groups"][0]["candidates"]
    assert compare==oldpack
    receipt=read(z,"prior-r1-terminal.json",p["prior_r1_receipt_sha256"])
    assert receipt["status"]=="SUCCESS" and receipt["prior_zip_sha256"]==p1["zip_sha256"]
    nested=z.read("prior-r1.zip")
    assert len(nested)==p1["zip_bytes"] and sha(nested)==p1["zip_sha256"]
    with zipfile.ZipFile(io.BytesIO(nested)) as z1:
        assert z1.testzip() is None and len(z1.namelist())==p1["entries"]
        maps1={};sources={};records=[];protected={}
        for pin in p1["candidates"]:
            cid=pin["id"];s,m,r,plan,diags=check_candidate(z1,cid,pin,p1["source_lines"],pin["diagnostics"])
            assert Counter(plan["classifications"].values())==pin["classes"]
            good={k:v for k,v in m.items() if set(v)<=std}
            assert all(good.get(k)==v for k,v in protected.items())
            protected.update(good)
            assert plan["protected_axioms"]==protected
            maps1[cid]=m;sources[cid]=s;records.append(r)
        assert read(z1,"summary.json",p1["summary_sha256"])["records"]==records
        assert maps1==receipt["raw_axiom_maps"] and len(protected)==17 and protected==receipt["protected_axioms"]
        assert maps1["AYDR1A1"]==maps1["AYDR1A2"]==protected
        chosen=sources[p1["selected"]]
        assert z.read("prior-r1-candidate.lean.txt")==chosen
        old=p1["edit"]["old"].encode();new=p1["edit"]["new"].encode()
        assert chosen.count(old)==1
        replay=chosen.replace(old,new,1)
    s,m,r,plan,diags=check_candidate(z,"AYDR2A0",p,172,[[92,"warning"]])
    assert replay==s and receipt["new_blob"]==blob(s) and receipt["new_sha256"]==sha(s)
    assert m==protected and plan["protected_axioms"]==protected and Counter(plan["classifications"].values())=={"clean":16,"warning":1}
    assert plan["classifications"]["MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_weight_cont"]=="warning"
    assert "unused in theorem" in diags[0]["message"] and "p4Q2PZ37AYD_weight_cont" in diags[0]["message"] and "[NeZero n]" in diags[0]["message"]
    summary=read(z,"summary.json",p["summary_sha256"])
    assert summary["records"]==[r] and summary["winners"]=={} and summary["head"]==p["head"]
    assert read(z,"baseline-cache-receipt.json",p["baseline_receipt_sha256"])["runtime"]["head_sha"]==pack["baseline_commit"]
    old=p["edit"]["old"].encode();new=p["edit"]["new"].encode()
    assert s.count(old)==1
    patched=s.replace(old,new,1)
    entry=pack["groups"][0]["candidates"][0]
    assert patched==Path(entry["path"]).read_bytes() and blob(patched)==entry["blob"]==p["new_blob"]
    assert sha(patched)==p["new_sha256"] and len(patched.splitlines())==p["new_lines"]
    evidence={"status":"SUCCESS","prior_run":p["run"],"prior_job":p["job"],"prior_artifact":p["artifact"],"prior_zip_sha256":sha(raw),"nested_r1_zip_sha256":sha(nested),"prior_source_sha256":sha(s),"new_sha256":sha(patched),"new_blob":blob(patched),"protected_axioms":protected,"raw_axiom_maps":dict(maps1,AYDR2A0=m),"edit":p["edit"]}
    (out/"prior-r2-terminal.json").write_text(json.dumps(evidence,sort_keys=True,indent=2)+"\n")
    (out/"prior-r2-candidate.lean.txt").write_bytes(s)
print("AYD_R2_TERMINAL_REPAIR_BINDING_SUCCESS: 68/68 raw maps, 17 protected, nested R1 replay, exact warning repair",flush=True)
