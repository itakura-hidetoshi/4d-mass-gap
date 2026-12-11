#!/usr/bin/env python3
"""Rebind actual AZT Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZT_CACHE_RECEIPT"])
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
success(parent["run"],parent["job"],parent["head"])
success(ci["independent_run"],ci["independent_job"],ci["formal_head"])
success(ci["run_id"],ci["job_id"],ci["head_sha"])
standard={"Classical.choice","Quot.sound","propext"}

def j(z,n): return json.loads(z.read(n))
def exact_index(full,compact,total,kept):
    rows=j(compact,"full-evidence-index.json")
    assert len(rows)==total and len({x["path"] for x in rows})==total
    assert {x["path"] for x in rows}==set(full.namelist())
    included={x["path"] for x in rows if x["included"]}
    assert len(included)==kept and set(compact.namelist())==included|{"full-evidence-index.json"}
    for x in rows:
        data=full.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert compact.read(x["path"])==data
    nested=[n for n in full.namelist() if n.endswith(".zip")]
    assert len(nested)==0
    for n in nested:
        with zipfile.ZipFile(io.BytesIO(full.read(n))) as nz: assert nz.testzip() is None
    return {"full_index_verified":total,"compact_files_verified":kept,"nested_crc":len(nested)}

def raw_observation(z,n):
    raw=j(z,n)["result"]
    result=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==result
    return result

def raw_axioms(result):
    ax={}
    for x in result["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",x["message"],re.S)
        if m: ax[m.group(1)]=sorted(y.strip() for y in m.group(2).split(","))
    return ax

def coverage_axioms(cov):
    return {x["name"]:sorted(x["axioms"]) for x in cov["rows"] if x["axioms"] is not None}


from collections import Counter
pin=cfg["azu_r1_failure"]
run=read("/actions/runs/"+str(pin["run"]))
job=read("/actions/jobs/"+str(pin["job"]))
assert run["head_sha"]==pin["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
assert any(s["name"]=="Evaluate full source before any CodeAI repair; MCP first and direct Lean second" and s["conclusion"]=="failure" for s in job["steps"])
for n in ("Re-evaluate exact AZT parent and fixed historical AZT/AZS/AZR/AZQ/AZO audit","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==n and s["conclusion"]=="success" for s in job["steps"])
full=pin["full"];compact=pin["compact"]
with archive("AZU-R1-full.zip",full["artifact"],full["bytes"],full["digest"],pin["run"],pin["head"],retain=False) as f, \
     archive("AZU-R1-compact.zip",compact["artifact"],compact["bytes"],compact["digest"],pin["run"],pin["head"],retain=False) as s:
    checked=exact_index(f,s,49,49)
    assert s.read("fixed-head.txt").decode().strip()==pin["head"]
    for n,h in pin["hashes"].items():
        assert sha(s.read(n))==h
    old=s.read("AZU/AZUR1A0/Candidate.lean")
    assert blob(old)==pin["source_blob"] and sha(old)==pin["source_sha256"]
    declared=j(s,"fixed-pack.json")["groups"][0]["declarations"]
    assert declared==pack["groups"][0]["declarations"] and len(declared)==19
    protected=pin["protected_axioms"]
    assert j(s,"observed-axiom-preservation.json")["axioms"]==protected
    assert len(protected)==2 and all(set(a)==standard for a in protected.values())
    for k in range(3):
        pre=f"AZU/AZUR1A{k}/"
        data=s.read(pre+"Candidate.lean"); cov=j(s,pre+"full-source-evaluation.json")
        obs=raw_observation(s,pre+"mcp-observation-1.json")
        assert obs["success"] is False and obs["partial"] is False and obs["timed_out"] is False
        assert cov["terminal"] and cov["complete"] and cov["source_sha256"]==sha(data) and cov["observed_scope"]==[1,232] and cov["accounted_declarations"]==19
        counts=Counter(x["severity"] for x in cov["all_diagnostics"])
        rawcounts=Counter(x["severity"] for x in obs["items"] if x["severity"] in ("error","warning"))
        assert counts==rawcounts=={"error":pin["errors"][k],"warning":pin["warnings"][k]}
        assert any(x["line"]==42 and "Function expected at" in x["message"] and "Lp ℝ 2" in x["message"] for x in cov["all_diagnostics"])
        assert {r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}==protected
        assert all(raw_axioms(obs)[n]==v for n,v in protected.items())
    assert j(s,"summary.json")["winners"]=={}
    assert j(s,"summary.json")["source_promoted"] is False
    goal=j(s,"internal-repair/AZUR1A0/line-57/goal.json")["result"]
    assert json.loads(goal["content"][0]["text"])==goal["structuredContent"]
    assert any("sorry" in t for t in goal["structuredContent"]["goals_before"])
    trials=j(s,"internal-repair/AZUR1A0/line-57/trials.json")["result"]
    assert json.loads(trials["content"][0]["text"])==trials["structuredContent"]
    assert {"rfl","simp"} <= {t["snippet"] for t in trials["structuredContent"]["items"] if t["goals"]==[] and t["diagnostics"]==[]}
    entry=pack["groups"][0]["candidates"][0]
    new=Path(entry["path"]).read_bytes()
    before='local notation "H" => Lp ℝ (2 : ℝ≥0∞)'.encode()
    after='local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)'.encode()
    assert old.count(before)==1 and new==old.replace(before,after,1) and blob(new)==entry["blob"]
    assert sha((out/"azt-parent-replay.json").read_bytes())==pin["hashes"]["azt-parent-replay.json"]
    receipt={**checked,"source_blob":blob(old),"source_sha256":sha(old),"candidate_blob":blob(new),"candidate_sha256":sha(new),"prior_run":pin["run"],"prior_job":pin["job"],"prior_errors":pin["errors"],"prior_warnings":pin["warnings"],"protected_axioms":protected,"typed_goal_obstruction_verified":True,"root_repair_only":True,"rejected_trials":["rfl","simp"],"prior_digest":full["digest"],"prior_compact_digest":compact["digest"]}
    (out/"azu-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("AZU_R1_ACTUAL_FAILURE_ROOT_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
