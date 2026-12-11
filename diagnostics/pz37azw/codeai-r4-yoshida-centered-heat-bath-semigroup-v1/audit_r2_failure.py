#!/usr/bin/env python3
"""Exact AZW R2 proof-failure replay and immutable R1 infrastructure replay."""
import hashlib,io,json,os,re,subprocess,sys,tempfile,urllib.request,urllib.error,zipfile
from pathlib import Path
p=Path(os.environ["PACK"])
pack=json.loads(p.read_text()); cfg=pack["codeai_repair"]; pin=cfg["azw_r2_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def get(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def archive(spec):
    aid=spec["artifact"]; a=get("/actions/artifacts/"+str(aid))
    assert not a["expired"] and a["size_in_bytes"]==spec["bytes"] and a["digest"]=="sha256:"+spec["digest"]
    assert a["workflow_run"]["id"]==pin["run"] and a["workflow_run"]["head_sha"]==pin["head"]
    req=urllib.request.Request(root+"/actions/artifacts/"+str(aid)+"/zip",headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
        raise RuntimeError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as res: raw=res.read(spec["bytes"]+1)
    assert len(raw)==spec["bytes"] and sha(raw)==spec["digest"]
    z=zipfile.ZipFile(io.BytesIO(raw)); assert z.testzip() is None
    return z
run=get("/actions/runs/"+str(pin["run"])); job=get("/actions/jobs/"+str(pin["job"]))
assert run["head_sha"]==pin["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s for s in job["steps"]}
for n in ["Replay actual AZW R1 infrastructure failure with unchanged candidate","Verify exact full cache and no-build requested imports","Check exact restored AZV independently certified module","Preserve compact current audit companion"]:
    assert steps[n]["conclusion"]=="success",n
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]["conclusion"]=="failure"
def j(z,n): return json.loads(z.read(n))
with archive(pin["full"]) as f, archive(pin["compact"]) as c:
    idx=j(c,"full-evidence-index.json")
    assert len(idx)==34 and len({x["path"] for x in idx})==34
    assert set(f.namelist())=={x["path"] for x in idx}
    assert set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for x in idx:
        data=f.read(x["path"])
        assert x["included"] and len(data)==x["bytes"] and sha(data)==x["sha256"] and c.read(x["path"])==data
    assert all(sha(f.read(n))==h for n,h in pin["hashes"].items())
    for n,h in cfg["parent_sandbox"]["historical_receipts"].items():
        assert sha(f.read(n))==h and f.read(n)==(out/n).read_bytes()
    assert f.read("azv-parent-replay.json")== (out/"azv-parent-replay.json").read_bytes()
    stem="AZW/AZWR2A0/"
    raw=f.read(stem+"Candidate.lean")
    assert len(raw)==7640 and len(raw.splitlines())==154 and sha(raw)==pin["source_sha256"] and blob(raw)==pin["source_blob"]
    assert raw==p.with_name("r2-observed.lean.txt").read_bytes()
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    obs=j(f,stem+"mcp-observation-1.json")["result"]; result=obs["structuredContent"]["result"]
    assert json.loads(obs["content"][0]["text"])==result
    ax={}
    for x in result["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",x["message"],re.S)
        if m:
            assert m[1] not in ax
            ax[m[1]]=sorted(y.strip() for y in m[2].split(","))
    cov=j(f,stem+"full-source-evaluation.json")
    assert cov["complete"] is True and cov["terminal"] is True and cov["observed_scope"]==[1,154] and cov["accounted_declarations"]==14
    assert ax=={r["name"]:sorted(r["axioms"]) for r in cov["rows"]} and len(ax)==14
    std=["Classical.choice","Quot.sound","propext"]
    protected=j(f,"observed-axiom-preservation.json")
    assert protected["source_sha256"]==pin["source_sha256"] and protected["axioms"]==pin["protected_axioms"] and len(protected["axioms"])==9
    assert all(ax[k]==v==std for k,v in protected["axioms"].items())
    assert sum("sorryAx" in v for v in ax.values())==5
    ds=cov["all_diagnostics"]
    assert {(x["line"],x["severity"]) for x in ds}=={(28,"warning"),(36,"error"),(58,"warning"),(84,"error")} and len(ds)==4
    assert any("NormedAlgebra ℚ" in x["message"] for x in ds if x["line"]==36)
    assert any("sq_le_sq₀" in x["message"] and ".mpr hs" in x["message"] for x in ds if x["line"]==84)
    assert any("unusedSectionVars" in x["message"] and "CompleteSpace E" in x["message"] for x in ds if x["line"]==28)
    assert any("unnecessarySeqFocus" in x["message"] for x in ds if x["line"]==58)
    plan=j(f,"internal-repair/AZWR2A0/whole-source-repair-plan.json")
    cls=plan["classifications"]; pre="MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_"
    assert {n for n,v in cls.items() if v=="direct"}=={pre+"flow_add",pre+"flow_decay"}
    assert {n for n,v in cls.items() if v=="dependency_obstruction"}=={pre+n for n in ["semigroup_add","semigroup_decay","semigroup_opNorm"]}
    assert {n for n,v in cls.items() if v=="warning"}=={pre+"flow_zero",pre+"weighted_derivative"}
    assert {n for n,v in cls.items() if v in ("clean","warning")}==set(pin["protected_axioms"])
    count=clean=0
    for line in (36,84):
        tr=j(f,"internal-repair/AZWR2A0/line-"+str(line)+"/trials.json")["result"]
        trials=tr["structuredContent"]["items"]
        assert json.loads(tr["content"][0]["text"])["items"]==trials and len(trials)==8
        count+=len(trials)
        clean+=sum(t.get("timed_out") is False and t.get("goals")==[] and isinstance(t.get("diagnostics"),list) and not any(d.get("severity") in ("error","warning") for d in t["diagnostics"] if isinstance(d,dict)) for t in trials)
    assert count==16 and clean==0
    summary=j(f,"summary.json"); rec=j(f,stem+"receipt.json")
    assert summary["head"]==pin["head"] and summary["baseline_commit"]==pack["baseline_commit"] and summary["baseline_tree_preserved"] is True
    assert summary["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted" and not summary["winners"]
    assert summary["mcp_calls"]==5 and summary["mcp_client_starts"]==1 and rec["direct_called"] is False
    oldpack=f.read("fixed-pack.json")
    assert blob(oldpack)==pin["pack_blob"]
    prior=json.loads(oldpack)
    assert prior["codeai_repair"]["azw_r1_infrastructure_failure"]==cfg["azw_r1_infrastructure_failure"]
    oldentry=prior["groups"][0]["candidates"][0]
    oldcandidate=Path(oldentry["path"])
    assert oldcandidate.is_relative_to("diagnostics") and not oldcandidate.exists()
    historical=p.with_name("audit_r1_infrastructure.py").resolve()
    assert blob(historical.read_bytes())==pin["prior_audit_blob"]
    oldcandidate.parent.mkdir(parents=True,exist_ok=True)
    try:
        oldcandidate.write_bytes(raw)
        with tempfile.TemporaryDirectory(prefix="azw-r2-history-",dir=os.environ["RUNNER_TEMP"]) as td:
            oldpackpath=Path(td)/"fixed-pack.json"
            oldpackpath.write_bytes(oldpack)
            subprocess.run([sys.executable,str(historical)],env={**os.environ,"PACK":str(oldpackpath)},check=True,timeout=600)
        assert (out/"azw-r1-infrastructure-replay.json").read_bytes()==f.read("azw-r1-infrastructure-replay.json")
    finally:
        oldcandidate.unlink(missing_ok=True)
receipt={"head":pin["head"],"run":pin["run"],"job":pin["job"],"source_sha256":pin["source_sha256"],"source_blob":pin["source_blob"],"full_digest":pin["full"]["digest"],"compact_digest":pin["compact"]["digest"],"full_index_verified":34,"compact_files_verified":34,"raw_axioms":14,"protected_axioms":pin["protected_axioms"],"direct_errors":2,"warnings":2,"dependency_obstructions":3,"trials":16,"clean_trial_successes":0,"r1_actual_replay":True,"full_original_repeated_in_output":False}
(out/"azw-r2-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZW_R2_ACTUAL_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
