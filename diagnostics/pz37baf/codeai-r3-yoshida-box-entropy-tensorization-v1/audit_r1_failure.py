#!/usr/bin/env python3
"""Rebind actual BAE Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["BAE_CACHE_RECEIPT"])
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

pin=cfg["baf_r1_failure"]
old=read("/actions/runs/"+str(pin["run"]))
job=read("/actions/jobs/"+str(pin["job"]))
assert old["head_sha"]==pin["head"] and old["status"]=="completed" and old["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
for name in ("Bind pack and source pins","Re-evaluate exact BAE parent and all fixed historical actual archives","Verify exact full cache and no-build requested imports","Check exact restored BAE independently certified module","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert steps[name]=="success",name
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
def arc(key):
    a=pin[key]
    return archive(key+".zip",a["artifact"],a["bytes"],a["digest"],pin["run"],pin["head"],retain=False)
standard={"Classical.choice","Quot.sound","propext"}
with arc("full") as f, arc("compact") as c:
    idx=c.read("full-evidence-index.json")
    assert sha(idx)==pin["index_sha256"]
    rows=json.loads(idx)
    assert len(rows)==52 and len({r["path"] for r in rows})==52
    assert set(f.namelist())=={r["path"] for r in rows} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for row in rows:
        data=f.read(row["path"])
        assert row["included"] and len(data)==row["bytes"] and sha(data)==row["sha256"] and c.read(row["path"])==data
    for n,h in pin["hashes"].items(): assert sha(f.read(n))==h,n
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    assert blob(f.read("fixed-pack.json"))==pin["pack_blob"]
    for n,h in parent["historical_receipts"].items():
        assert sha(f.read(n))==h and f.read(n)==(out/n).read_bytes(),n
    assert f.read("bae-parent-replay.json")== (out/"bae-parent-replay.json").read_bytes()
    p="BAF/BAFR1A0/"
    src=f.read(p+"Candidate.lean")
    assert len(src.splitlines())==272 and sha(src)==pin["source_sha256"] and blob(src)==pin["source_blob"]
    cov=json.loads(f.read(p+"full-source-evaluation.json"))
    raw=json.loads(f.read(p+"mcp-observation-1.json"))["result"]
    obs=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==obs
    ax={}
    for item in obs["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",item["message"],re.S)
        if m:
            assert m[1] not in ax
            ax[m[1]]=sorted(y.strip() for y in m[2].split(","))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,272] and cov["accounted_declarations"]==10 and cov["source_sha256"]==sha(src)
    assert len(ax)==10 and ax=={row["name"]:sorted(row["axioms"]) for row in cov["rows"]}
    protected={n:a for n,a in ax.items() if set(a)==standard}
    assert len(protected)==2 and protected==pin["protected_axioms"] and sum("sorryAx" in a for a in ax.values())==8
    assert protected==json.loads(f.read("observed-axiom-preservation.json"))["axioms"]
    diags=cov["all_diagnostics"]
    assert [x["line"] for x in diags]==pin["diagnostic_lines"] and len(diags)==3
    assert [x["severity"] for x in diags]==["error","error","warning"]
    assert "inv_le_inv₀" in diags[0]["message"] and "rewrite" in diags[1]["message"] and "would suffice" in diags[2]["message"]
    plan=json.loads(f.read("internal-repair/BAFR1A0/whole-source-repair-plan.json"))["classifications"]
    assert len(plan)==10 and plan["MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_corrected_convex"]=="direct" and plan["MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_block_remainder"]=="direct" and plan["MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_remainder_lower"]=="warning"
    assert list(plan.values()).count("direct")==2 and list(plan.values()).count("warning")==1 and list(plan.values()).count("dependency_obstruction")==5 and list(plan.values()).count("clean")==2
    rec=json.loads(f.read(p+"receipt.json"))
    assert rec["candidate"]=="BAFR1A0" and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    entry=pack["groups"][0]["candidates"][0]
    assert src==Path(entry["path"]).with_name("r1-observed.lean.txt").read_bytes()
    expected=src.decode()
    assert len(pin["repair_spans"])==3
    for before,after in pin["repair_spans"]:
        assert expected.count(before)==1
        expected=expected.replace(before,after,1)
    assert expected.encode()==Path(entry["path"]).with_name("r2-observed.lean.txt").read_bytes()
    summary=json.loads(f.read("summary.json"))
    assert not summary["winners"] and len(summary["records"])==1 and summary["mcp_calls"]==5 and not summary["independent_ci_success"]
receipt={"head":pin["head"],"run":pin["run"],"source_sha256":pin["source_sha256"],"source_blob":pin["source_blob"],"full_index_verified":52,"compact_files_verified":52,"candidate_count":1,"axiom_count":10,"protected_axioms":protected,"diagnostic_lines":pin["diagnostic_lines"],"classification":pin["classification"],"r1_actual_archives_rechecked":True,"parent_replay_sha256":pin["hashes"]["bae-parent-replay.json"],"whole_source_observed":True,"prior_candidate_accepted":False}
(out/"baf-r1-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("BAF_R1_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
