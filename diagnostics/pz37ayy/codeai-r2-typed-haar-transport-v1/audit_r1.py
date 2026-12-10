#!/usr/bin/env python3
"""Rebind actual AYX Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYX_CACHE_RECEIPT"])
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
# Replay actual terminal R1 evidence and exact local proof repairs.
from collections import Counter
f=cfg["failed_r1"]
run=read("/actions/runs/"+str(f["run"]))
job=read("/actions/jobs/"+str(f["job"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={x["name"]:x["conclusion"] for x in job["steps"]}
assert steps["Re-evaluate exact AYX Sandbox and independent artifacts"]=="success"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
assert steps["Preserve all candidate and cache evidence"]=="success"
a=f["compact"];b=f["full"];pref="AYY/AYYR1A0/";repair="internal-repair/AYYR1A0/"
with archive("AYY-R1-compact.zip",a["artifact"],a["bytes"],a["digest"],f["run"],f["head"]) as c, archive("AYY-R1-full.zip",b["artifact"],b["bytes"],b["digest"],f["run"],f["head"],retain=False) as z:
    index=json.loads(c.read("full-evidence-index.json"))
    assert sha(c.read("full-evidence-index.json"))==f["index_sha256"]
    included=[x for x in index if x["included"] is True]
    assert len(index)==f["full_index"] and len({x["path"] for x in index})==len(index)
    assert len(included)==f["compact_files"] and set(c.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    assert set(z.namelist())=={x["path"] for x in index}
    for item in index:
        data=z.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"],item["path"]
        if item["included"]: assert c.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as inner: assert inner.testzip() is None
    assert c.read("fixed-head.txt").decode().strip()==f["head"]
    for path,key in [("fixed-pack.json","fixed_pack_sha256"),(pref+"full-source-evaluation.json","coverage_sha256"),(pref+"receipt.json","receipt_sha256"),(pref+"mcp-observation-1.json","terminal_response_sha256"),(repair+"whole-source-repair-plan.json","repair_plan_sha256"),("observed-axiom-preservation.json","protected_sha256"),("ayx-parent-replay.json","parent_replay_sha256"),(repair+"line-270/goal.json","goal_sha256"),(repair+"line-270/trials.json","trials_sha256")]:
        assert sha(c.read(path))==f[key],path
    source=c.read(pref+"Candidate.lean")
    assert sha(source)==f["source_sha256"] and blob(source)==f["source_blob"] and len(source.splitlines())==389
    cov=json.loads(c.read(pref+"full-source-evaluation.json"));rec=json.loads(c.read(pref+"receipt.json"))
    plan=json.loads(c.read(repair+"whole-source-repair-plan.json"));protected=json.loads(c.read("observed-axiom-preservation.json"))["axioms"]
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,389] and cov["accounted_declarations"]==28 and cov["source_sha256"]==sha(source)
    assert rec["full_source_evaluation"]==cov and rec["mcp_called"] and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["protected_axioms"]==protected
    assert Counter(plan["classifications"].values())=={"clean":22,"direct":3,"dependency_obstruction":3}
    assert {k.split("AYY_")[-1] for k,v in plan["classifications"].items() if v=="direct"}=={"union_average","joint_markov","bind_marginals"}
    assert len(protected)==22 and all(set(a)=={"Classical.choice","Quot.sound","propext"} for a in protected.values())
    assert protected=={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert sorted(d["line"] for d in cov["all_diagnostics"])==f["diagnostic_lines"] and all(d["severity"]=="error" for d in cov["all_diagnostics"])
    raw=json.loads(c.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"] and not payload["success"] and payload["still_elaborating_lines"] is None
    observed={k:sorted(x.strip() for x in v.split(",") if x.strip()) for item in payload["items"] if item["severity"]=="info" for k,v in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",item["message"])}
    assert observed=={r["name"]:r["axioms"] for r in cov["rows"]}
    assert sorted(item["line"] for item in payload["items"] if item["severity"]!="info")==f["diagnostic_lines"]
    for file in ("goal.json","trials.json"):
        raw=json.loads(c.read(repair+"line-270/"+file))["result"]
        assert json.loads(raw["content"][0]["text"])==raw["structuredContent"]
    goal=json.loads(c.read(repair+"line-270/goal.json"))["result"]["structuredContent"]
    assert any("IsMarkovKernel" in g for g in goal["goals_before"])
    trials=json.loads(c.read(repair+"line-270/trials.json"))["result"]["structuredContent"]
    assert not any(i.get("goals")==[] and not i.get("timed_out") and not any(d.get("severity") in ("error","warning") for d in i.get("diagnostics",[])) for i in trials["items"])
    text=source.decode();revised=text
    for patch in f["patches"]:
        assert all(line in f["diagnostic_lines"] for line in patch["lines"])
        assert revised.count(patch["before"])==1
        revised=revised.replace(patch["before"],patch["after"],1)
    reverse=revised
    for patch in reversed(f["patches"]):
        assert reverse.count(patch["after"])==1
        reverse=reverse.replace(patch["after"],patch["before"],1)
    assert reverse==text
    candidate=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert candidate==revised.encode() and blob(candidate)==f["revised_blob"] and len(candidate.splitlines())==f["revised_lines"]
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYY_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(text))==28 and targets(text)==targets(revised)
    assert re.findall(r"(?m)^(?:import |#print axioms |set_option ).*$",text)==re.findall(r"(?m)^(?:import |#print axioms |set_option ).*$",revised)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
    summary=json.loads(c.read("summary.json"))
    assert summary["head"]==f["head"] and summary["mcp_calls"]==3 and summary["mcp_client_starts"]==1 and not summary["winners"] and not summary["source_promoted"] and len(summary["records"])==1
    receipt={"head":f["head"],"source_sha256":sha(source),"source_blob":blob(source),"terminal":True,"observations":1,"full_index_verified":len(index),"compact_files_verified":len(included),"revised_sha256":sha(candidate),"revised_blob":blob(candidate),"target_contract_preserved":True,"protected_axioms":protected,"root_diagnostics":f["diagnostic_lines"],"full_original_downloaded_in_this_run":True}
    (out/"ayy-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("AYY_R1_TERMINAL_REPAIR_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
