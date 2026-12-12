#!/usr/bin/env python3
"""Rebind actual BAA Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["BAA_CACHE_RECEIPT"])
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

pin=cfg["bab_r1_failure"]
old=read("/actions/runs/"+str(pin["run"]))
job=read("/actions/jobs/"+str(pin["job"]))
assert old["head_sha"]==pin["head"] and old["status"]=="completed" and old["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
for name in ("Bind pack and source pins","Re-evaluate exact BAA parent and all fixed historical actual archives","Verify exact full cache and no-build requested imports","Check exact restored BAA independently certified module","Preserve compact current audit companion"):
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
    assert len(rows)==46 and len({r["path"] for r in rows})==46
    assert set(f.namelist())=={r["path"] for r in rows} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for row in rows:
        data=f.read(row["path"])
        assert row["included"] and len(data)==row["bytes"] and sha(data)==row["sha256"] and c.read(row["path"])==data
    for n,h in pin["hashes"].items(): assert sha(f.read(n))==h,n
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    assert blob(f.read("fixed-pack.json"))==pin["pack_blob"]
    for n,h in parent["historical_receipts"].items():
        assert sha(f.read(n))==h and f.read(n)==(out/n).read_bytes(),n
    assert f.read("baa-parent-replay.json")== (out/"baa-parent-replay.json").read_bytes()
    protected={}
    sources=[]
    for i in range(2):
        p=f"BAB/BABR1A{i}/"
        src=f.read(p+"Candidate.lean");sources.append(src)
        assert len(src.splitlines())==349
        assert sha(src)==pin["source_sha256" if i==0 else "second_sha256"]
        assert blob(src)==pin["source_blob" if i==0 else "second_blob"]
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
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,349] and cov["accounted_declarations"]==18 and cov["source_sha256"]==sha(src)
        assert len(ax)==18 and ax=={row["name"]:sorted(row["axioms"]) for row in cov["rows"]}
        good={n:a for n,a in ax.items() if set(a)==standard}
        assert len(good)==11 and good==pin["protected_axioms"] and sum("sorryAx" in a for a in ax.values())==7
        protected.update(good)
        diags=cov["all_diagnostics"]
        assert [x["line"] for x in diags]==pin["diagnostic_lines"][i]
        assert sum(x["severity"]=="error" for x in diags)==10 and sum(x["severity"]=="warning" for x in diags)==(5 if i==0 else 3)
        errors=[x["message"] for x in diags if x["severity"]=="error"]
        assert sum("Tactic "+chr(96)+"rewrite"+chr(96)+" failed" in m for m in errors)==6
        assert sum("Invalid field" in m for m in errors)==4
        plan=json.loads(f.read(f"internal-repair/BABR1A{i}/whole-source-repair-plan.json"))["classifications"]
        assert len(plan)==18 and list(plan.values()).count("direct")==4
        rec=json.loads(f.read(p+"receipt.json"))
        assert rec["candidate"]==f"BABR1A{i}" and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    assert protected==json.loads(f.read("observed-axiom-preservation.json"))["axioms"]
    assert sources[0].replace(b"field_simp [ha.ne'] <;> ring",b"field_simp [ha.ne']",1)==sources[1]
    entry=pack["groups"][0]["candidates"][0]
    assert sources[0]==Path(entry["path"]).with_name("r1-observed.lean.txt").read_bytes()
    summary=json.loads(f.read("summary.json"))
    assert not summary["winners"] and len(summary["records"])==2 and summary["mcp_calls"]==2 and not summary["independent_ci_success"]
receipt={"head":pin["head"],"run":pin["run"],"source_sha256":pin["source_sha256"],"source_blob":pin["source_blob"],"full_index_verified":46,"compact_files_verified":46,"candidate_count":2,"axiom_count":18,"protected_axioms":protected,"diagnostic_lines":pin["diagnostic_lines"],"classification":pin["classification"],"r1_actual_archives_rechecked":True,"parent_replay_sha256":pin["hashes"]["baa-parent-replay.json"],"whole_source_observed":True,"prior_candidate_accepted":False}
(out/"bab-r1-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("BAB_R1_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
