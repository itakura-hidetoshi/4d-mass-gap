#!/usr/bin/env python3
"""Re-observe the exact R1 terminal archive and replay bounded structural repairs."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["prior_terminal_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
api=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
def request(path):
    return urllib.request.Request(api+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
def read(path):
    with urllib.request.urlopen(request(path),timeout=30) as res: return json.load(res)
run=read("/actions/runs/"+str(f["run"]))
assert run["id"]==f["run"] and run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(f["job"]))
assert job["run_id"]==f["run"] and job["conclusion"]=="failure"
arts=read("/actions/runs/"+str(f["run"])+"/artifacts")["artifacts"]
a=next(x for x in arts if x["id"]==f["artifact"])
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
(out/"prior-r1-evidence.zip").write_bytes(data)
with zipfile.ZipFile(io.BytesIO(data)) as z:
    assert z.testzip() is None and len(z.namelist())==f["entries"]
    p="AXV/AXVR1A0/"
    src=z.read(p+"Candidate.lean")
    assert blob(src)==f["source_blob"] and sha(src)==f["source_sha256"] and len(src.splitlines())==f["source_lines"]
    c=z.read(p+"full-source-evaluation.json"); rr=z.read(p+"receipt.json"); m=z.read(p+"mcp-observation-1.json")
    assert sha(c)==f["coverage_sha256"] and sha(rr)==f["receipt_sha256"] and sha(m)==f["mcp_sha256"]
    cov=json.loads(c); rec=json.loads(rr)
    raw=json.loads(m)["result"]; terminal=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==terminal
    assert terminal["success"] is False and terminal["partial"] is False and terminal["timed_out"] is False and terminal["failed_dependencies"]==[] and terminal["still_elaborating_lines"] in (None,[])
    assert cov==rec["full_source_evaluation"] and cov["complete"] and cov["terminal"] and not cov["partial"]
    assert cov["source_sha256"]==sha(src) and cov["accounted_declarations"]==31 and cov["observed_scope"]==[1,363]
    assert rec["source_head"]==f["head"] and rec["blob"]==blob(src) and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    ss=z.read("summary.json"); oo=z.read("internal-obstruction.json")
    assert sha(ss)==f["summary_sha256"] and sha(oo)==f["obstruction_sha256"]
    summary=json.loads(ss)
    assert summary["records"]==[rec] and summary["mcp_calls"]==3 and summary["internal_repair_transitions"]==[]
    assert "no certified zero-goal candidate" in summary["internal_loop_obstruction"]
    assert z.read("fixed-head.txt").decode().strip()==f["head"]
    assert sha(z.read("fixed-pack.json"))==f["fixed_pack_sha256"]
    assert sha(z.read("baseline-cache-receipt.json"))==f["baseline_receipt_sha256"]
    assert json.loads(z.read("baseline-cache-receipt.json"))["runtime"]==json.loads(os.environ["AXU_CACHE_RECEIPT"])
    assert [[d["line"],d["severity"]] for d in cov["all_diagnostics"]]==f["diagnostics"]
    for name,digest in [("goal",f["goal_sha256"]),("trials",f["trials_sha256"])]:
        b=z.read("internal-repair/R1/"+name+".json")
        assert sha(b)==digest
        x=json.loads(b)["result"]
        assert json.loads(x["content"][0]["text"])==x["structuredContent"]
        if name=="trials":
            assert [i["snippet"] for i in x["structuredContent"]["items"]]==["assumption","simp","aesop"]
            assert all(i["goals"] for i in x["structuredContent"]["items"])
    audit={}
    for item in terminal["items"]:
        msg=item["message"]
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",msg,re.S)
        if match: audit[match[1]]=sorted(x.strip() for x in match[2].split(",") if x.strip())
        else:
            match=re.fullmatch(r"'([^']+)' does not depend on any axioms",msg)
            if match: audit[match[1]]=[]
    rows=cov["rows"]; short=lambda x:x["name"].split("AXV_")[1]
    assert [r["name"] for r in rows]==pack["groups"][0]["declarations"]
    assert audit=={r["name"]:r["axioms"] for r in rows if r["axioms"] is not None}
    assert len(audit)==30 and {short(r) for r in rows if r["axioms"] is None}==set(f["missing_axiom"])
    good={r["name"]:r["axioms"] for r in rows if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    warned={r["name"]:r["axioms"] for r in rows if r["status"]=="DIAGNOSTIC_PRESENT"}
    direct={short(r) for r in rows if any(d["severity"]=="error" for d in r["diagnostics"])}
    dep={short(r) for r in rows if r["status"]=="AXIOM_OBSTRUCTION" and not r["diagnostics"]}
    assert len(good)==f["good"] and {n.split("AXV_")[1] for n in warned}==set(f["warning_only"])
    assert direct==set(f["direct"]) and dep==set(f["dependencies"])
    prior={**good,**warned}
    assert len(prior)==16 and all(set(a)<={"Classical.choice","Quot.sound","propext"} for a in prior.values())
    patched=src
    for edit in f["exact_repairs"]:
        old=edit["old"].encode(); new=edit["new"].encode()
        assert patched.count(old)==edit["count"]
        patched=patched.replace(old,new)
    seed=pack["groups"][0]["candidates"][0]
    assert patched==Path(seed["path"]).read_bytes() and blob(patched)==seed["blob"] and len(patched.splitlines())==368
(out/"prior-r1-terminal.json").write_text(json.dumps({"status":"SUCCESS","source_sha256":sha(src),"source_blob":blob(src),"new_sha256":sha(patched),"new_blob":blob(patched),"good_axioms":good,"warning_only_axioms":warned,"preserve_axioms":prior},sort_keys=True,indent=2)+"\n")
print("AXV_R1_TERMINAL_REOBSERVED",len(good),len(warned),len(direct),len(dep),len(audit),flush=True)
