#!/usr/bin/env python3
"""Rebind actual AYV Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYV_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert re.fullmatch(r"sha256:[0-9a-f]{64}",rt["artifact_digest"]) and 0<rt["artifact_bytes"]<=1048576
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def archive(label,aid,size,digest,run,head,retain=True):
    assert re.fullmatch(r"[0-9a-f]{64}",digest) and type(size) is int and size>0
    a=read("/actions/artifacts/"+str(aid))
    assert a["size_in_bytes"]==size and a["digest"]=="sha256:"+digest and not a["expired"]
    assert a["workflow_run"]["id"]==run and a["workflow_run"]["head_sha"]==head
    try:
        urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(aid)+"/zip",headers=headers),timeout=30)
        raise RuntimeError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as res:
        raw=res.read(size+1)
    assert len(raw)==size and sha(raw)==digest
    if retain: (out/label).write_bytes(raw)
    z=zipfile.ZipFile(io.BytesIO(raw))
    assert z.testzip() is None
    return z
def success(runid,jobid,head):
    run=read("/actions/runs/"+str(runid))
    assert run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="success"
    job=read("/actions/jobs/"+str(jobid))
    assert job["run_id"]==runid and job["status"]=="completed" and job["conclusion"]=="success"
# Independently replay actual R2B full terminal evidence.
from collections import Counter
f=cfg["failed_r2b"]
run=read("/actions/runs/"+str(f["run"]))
job=read("/actions/jobs/"+str(f["job"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={x["name"]:x["conclusion"] for x in job["steps"]}
assert steps["Replay exact R2 harness obstruction without treating it as a mathematical failure"]=="success"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
assert steps["Preserve all candidate and cache evidence"]=="success"
a=f["compact"]; b=f["full"]; pref="AYW/AYWR2BA0/"; repair="internal-repair/AYWR2BA0/"
with archive("AYW-R2B-compact.zip",a["artifact"],a["bytes"],a["digest"],f["run"],f["head"]) as c, archive("AYW-R2B-full.zip",b["artifact"],b["bytes"],b["digest"],f["run"],f["head"],retain=False) as z:
    index=json.loads(c.read("full-evidence-index.json"))
    assert sha(c.read("full-evidence-index.json"))==f["index_sha256"]
    included=[x for x in index if x["included"] is True]
    assert len(index)==f["full_index"] and len({x["path"] for x in index})==len(index)
    assert len(included)==f["compact_files"] and set(c.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    assert set(z.namelist())=={x["path"] for x in index}
    for item in index:
        data=z.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        if item["included"]: assert c.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as inner: assert inner.testzip() is None
    assert c.read("fixed-head.txt").decode().strip()==f["head"]
    for path,key in [("fixed-pack.json","fixed_pack_sha256"),(pref+"full-source-evaluation.json","coverage_sha256"),(pref+"receipt.json","receipt_sha256"),(pref+"mcp-observation-1.json","terminal_response_sha256"),(repair+"whole-source-repair-plan.json","repair_plan_sha256"),("observed-axiom-preservation.json","protected_sha256"),(repair+"line-262/goal.json","goal_sha256"),(repair+"line-262/trials.json","trials_sha256"),("contract-boundary-regression.json","contract_regression_sha256"),("ayw-r2-harness-replay.json","r2_replay_sha256")]:
        assert sha(c.read(path))==f[key],path
    source=c.read(pref+"Candidate.lean")
    assert source==Path(f["historical_path"]).read_bytes() and sha(source)==f["source_sha256"] and blob(source)==f["source_blob"] and len(source.splitlines())==326
    cov=json.loads(c.read(pref+"full-source-evaluation.json"))
    rec=json.loads(c.read(pref+"receipt.json"))
    plan=json.loads(c.read(repair+"whole-source-repair-plan.json"))
    protected=json.loads(c.read("observed-axiom-preservation.json"))["axioms"]
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,326] and cov["accounted_declarations"]==28 and cov["source_sha256"]==sha(source)
    assert rec["full_source_evaluation"]==cov and rec["mcp_called"] and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["protected_axioms"]==protected
    assert Counter(plan["classifications"].values())=={"clean":27,"direct":1}
    assert plan["classifications"][f["target"]]=="direct"
    assert len(protected)==27 and all(set(a)=={"Classical.choice","Quot.sound","propext"} for a in protected.values())
    assert protected=={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert sorted(d["line"] for d in cov["all_diagnostics"])==f["diagnostic_lines"]
    raw=json.loads(c.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"] and not payload["success"] and payload["still_elaborating_lines"] is None
    observed={k:sorted(x.strip() for x in v.split(",") if x.strip()) for item in payload["items"] if item["severity"]=="info" for k,v in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",item["message"])}
    assert observed=={r["name"]:r["axioms"] for r in cov["rows"]}
    assert sorted(item["line"] for item in payload["items"] if item["severity"]=="error")==f["diagnostic_lines"]
    goal=json.loads(c.read(repair+"line-262/goal.json"))["result"]
    assert json.loads(goal["content"][0]["text"])==goal["structuredContent"]
    assert any("IsProbabilityMeasure (Coupling beta D A B)" in s for s in goal["structuredContent"]["goals_after"])
    trials=json.loads(c.read(repair+"line-262/trials.json"))["result"]
    assert json.loads(trials["content"][0]["text"])==trials["structuredContent"]
    assert not any(i.get("goals")==[] and not i.get("timed_out") and not any(d.get("severity") in ("error","warning") for d in i.get("diagnostics",[])) for i in trials["structuredContent"]["items"])
    prior=json.loads(c.read("ayw-r1-repair-replay.json"))
    assert all(protected.get(k)==v for k,v in prior["protected_axioms"].items())
    contract=json.loads(c.read("contract-boundary-regression.json"))
    assert contract["legacy_false_rejection_reproduced"] and contract["exact_local_contract_preserved"] and contract["negative_tests"]==4 and contract["candidate_sha256"]==sha(source)
    text=source.decode(); patch=f["patch"]
    assert text.count(patch["before"])==1
    revised=text.replace(patch["before"],patch["after"],1)
    assert revised.count(patch["after"])==1 and revised.replace(patch["after"],patch["before"],1)==text
    candidate=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert candidate==revised.encode() and sha(candidate)==f["revised_sha256"] and blob(candidate)==f["revised_blob"] and len(candidate.splitlines())==f["revised_lines"]
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYW_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(text))==28 and targets(text)==targets(revised)
    assert re.findall(r"(?m)^(?:import |#print axioms ).*$",text)==re.findall(r"(?m)^(?:import |#print axioms ).*$",revised)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
    summary=json.loads(c.read("summary.json"))
    assert summary["head"]==f["head"] and summary["mcp_calls"]==3 and not summary["winners"] and summary["source_promoted"] is False and len(summary["records"])==1
    receipt={"head":f["head"],"source_sha256":sha(source),"source_blob":blob(source),"terminal":True,"observations":1,"full_index_verified":len(index),"compact_files_verified":len(included),"revised_sha256":sha(candidate),"revised_blob":blob(candidate),"target_contract_preserved":True,"protected_axioms":protected,"root_diagnostics":[262,263],"full_original_downloaded_in_this_run":True}
    (out/"ayw-r2b-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("AYW_R2B_TERMINAL_REPAIR_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
