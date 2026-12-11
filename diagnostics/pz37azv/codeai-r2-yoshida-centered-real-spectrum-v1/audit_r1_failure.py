#!/usr/bin/env python3
"""Replay immutable AZV R1 failure from actual artifacts, retain only a bounded receipt."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
p=Path(os.environ["PACK"])
pack=json.loads(p.read_text()); cfg=pack["codeai_repair"]; pin=cfg["azv_r1_failure"]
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
assert any(s["conclusion"]=="failure" and s["name"]=="Evaluate full source before any CodeAI repair; MCP first and direct Lean second" for s in job["steps"])
assert any(s["conclusion"]=="success" and s["name"]=="Preserve compact current audit companion" for s in job["steps"])
def j(z,n): return json.loads(z.read(n))
with archive(pin["full"]) as f, archive(pin["compact"]) as c:
    idx=j(c,"full-evidence-index.json")
    assert len(idx)==29 and len({x["path"] for x in idx})==29
    assert set(f.namelist())=={x["path"] for x in idx}
    assert set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for x in idx:
        data=f.read(x["path"])
        assert x["included"] and len(data)==x["bytes"] and sha(data)==x["sha256"] and c.read(x["path"])==data
    assert all(sha(f.read(n))==h for n,h in pin["hashes"].items())
    assert all(sha(f.read(n))==h for n,h in cfg["parent_sandbox"]["historical_receipts"].items())
    stem="AZV/AZVR1A0/"
    raw=f.read(stem+"Candidate.lean")
    assert len(raw)==8814 and len(raw.splitlines())==181 and sha(raw)==pin["source_sha256"] and blob(raw)==pin["source_blob"]
    assert raw==p.with_name("r1-observed.lean.txt").read_bytes()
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
    assert cov["complete"] is True and cov["terminal"] is True and cov["observed_scope"]==[1,181] and cov["accounted_declarations"]==16
    assert ax=={r["name"]:sorted(r["axioms"]) for r in cov["rows"]} and len(ax)==16
    standard=["Classical.choice","Quot.sound","propext"]
    protected=j(f,"observed-axiom-preservation.json")
    assert protected["source_sha256"]==pin["source_sha256"] and protected["axioms"]==pin["protected_axioms"] and len(protected["axioms"])==10
    assert all(ax[k]==v==standard for k,v in protected["axioms"].items())
    assert sum("sorryAx" in v for v in ax.values())==6
    ds=cov["all_diagnostics"]; errors=[x for x in ds if x["severity"]=="error"]
    assert len(errors)==2 and sum(x["severity"]=="warning" for x in ds)==3 and {x["line"] for x in errors}=={81,114}
    assert any("adjoint_inner_right" in x["message"] or "ContinuousLinearMap.adjoint" in x["message"] for x in errors)
    assert any("unsolved goals" in x["message"] for x in errors)
    plan=j(f,"internal-repair/AZVR1A0/whole-source-repair-plan.json")
    cls=plan["classifications"]; pre="MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_"
    assert {n for n,v in cls.items() if v=="direct"}=={pre+"positiveGenerator_adjoint",pre+"shift_inner"}
    assert {n for n,v in cls.items() if v=="dependency_obstruction"}=={pre+n for n in ["below_gap_isUnit","below_gap_not_mem_spectrum","real_spectrum_lower","zero_not_mem_real_spectrum"]}
    assert {n for n,v in cls.items() if v=="clean"}==set(pin["protected_axioms"])
    tr=j(f,"internal-repair/AZVR1A0/line-81/trials.json")["result"]
    trials=tr["structuredContent"]["items"]
    assert json.loads(tr["content"][0]["text"])["items"]==trials and len(trials)==8
    clean=sum(t.get("timed_out") is False and t.get("goals")==[] and not t.get("diagnostics") for t in trials)
    assert clean==0
    summary=j(f,"summary.json"); rec=j(f,stem+"receipt.json")
    assert summary["head"]==pin["head"] and summary["baseline_commit"]==pack["baseline_commit"] and summary["baseline_tree_preserved"] is True
    assert summary["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted" and not summary["winners"]
    assert summary["mcp_calls"]==3 and summary["mcp_client_starts"]==1 and rec["direct_called"] is False
receipt={"head":pin["head"],"run":pin["run"],"job":pin["job"],"source_sha256":pin["source_sha256"],"source_blob":pin["source_blob"],"full_digest":pin["full"]["digest"],"compact_digest":pin["compact"]["digest"],"full_index_verified":29,"compact_files_verified":29,"raw_axioms":16,"protected_axioms":pin["protected_axioms"],"direct_errors":2,"warnings":3,"dependency_obstructions":4,"trials":8,"clean_trial_successes":0,"full_original_repeated_in_output":False}
(out/"azv-r1-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZV_R1_ACTUAL_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
