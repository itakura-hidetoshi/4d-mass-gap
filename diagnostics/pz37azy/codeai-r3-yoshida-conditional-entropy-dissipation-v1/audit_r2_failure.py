#!/usr/bin/env python3
"""Rebind actual AZX Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZX_CACHE_RECEIPT"])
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
pin=cfg["azy_r2_failure"]
old=read("/actions/runs/"+str(pin["run"]))
job=read("/actions/jobs/"+str(pin["job"]))
assert old["head_sha"]==pin["head"] and old["status"]=="completed" and old["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s for s in job["steps"]}
for name in ("Bind pack and source pins","Replay actual AZY R1 failure and protected declarations","Re-evaluate exact AZX parent and all fixed historical actual archives","Verify exact full cache and no-build requested imports","Check exact restored AZX independently certified module","Preserve compact current audit companion"):
    assert steps[name]["conclusion"]=="success",name
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]["conclusion"]=="failure"
def j(z,n): return json.loads(z.read(n))
def pinned(s,name):
    return archive(name,s["artifact"],s["bytes"],s["digest"],pin["run"],pin["head"],retain=False)
std={"Classical.choice","Quot.sound","propext"}
with pinned(pin["full"],"AZY-R2-full.zip") as f,pinned(pin["compact"],"AZY-R2-compact.zip") as c:
    idx=c.read("full-evidence-index.json")
    assert sha(idx)==pin["index_sha256"]
    rows=json.loads(idx)
    assert len(rows)==36 and len({r["path"] for r in rows})==36
    assert set(f.namelist())=={r["path"] for r in rows} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in rows:
        data=f.read(r["path"])
        assert r["included"] and len(data)==r["bytes"] and sha(data)==r["sha256"] and c.read(r["path"])==data
    for name,digest in pin["hashes"].items(): assert sha(f.read(name))==digest,name
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    assert blob(f.read("fixed-pack.json"))==pin["pack_blob"]
    for n,h in parent["historical_receipts"].items():
        assert sha(f.read(n))==h and f.read(n)==(out/n).read_bytes()
    assert f.read("azx-parent-replay.json")== (out/"azx-parent-replay.json").read_bytes()
    p="AZY/AZYR2A0/"
    src=f.read(p+"Candidate.lean")
    assert blob(src)==pin["source_blob"] and sha(src)==pin["source_sha256"] and len(src.splitlines())==242
    entry=pack["groups"][0]["candidates"][0]
    assert src==Path(entry["path"]).with_name("r2-observed.lean.txt").read_bytes()
    raw=j(f,p+"mcp-observation-1.json")["result"]
    obs=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==obs
    ax={}
    for i in obs["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",i["message"],re.S)
        if m:
            assert m[1] not in ax
            ax[m[1]]=sorted(t.strip() for t in m[2].split(",") if t.strip())
    cov=j(f,p+"full-source-evaluation.json")
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,242] and cov["accounted_declarations"]==17 and cov["source_sha256"]==sha(src)
    assert len(ax)==17 and ax=={r["name"]:sorted(r["axioms"]) for r in cov["rows"]}
    prot={r["name"]:sorted(r["axioms"]) for r in cov["rows"] if set(r["axioms"])==std and not r["diagnostics"]}
    assert len(prot)==14 and prot==pin["protected_axioms"]==j(f,"observed-axiom-preservation.json")["axioms"]
    assert sum("sorryAx" in v for v in ax.values())==3
    diags=cov["all_diagnostics"]
    assert [d["line"] for d in diags]==pin["diagnostic_lines"] and all(d["severity"]=="error" for d in diags)
    assert len(diags)==1 and "rewrite" in diags[0]["message"] and "Did not find an occurrence" in diags[0]["message"]
    assert "blockEntropy_nonneg" in " ".join(prot)
    assert all(prot.get(k)==v for k,v in cfg["azy_r1_failure"]["protected_axioms"].items())
    assert f.read("azy-r1-failure-replay.json")== (out/"azy-r1-failure-replay.json").read_bytes()
    assert "blockDissipation_ge" in " ".join(r["name"] for r in cov["rows"] if r["diagnostics"])
    rec=j(f,p+"receipt.json")
    assert rec["candidate"]=="AZYR2A0" and rec["failure_stage"]=="real_lean_mcp" and not rec["direct_called"]
    summary=j(f,"summary.json")
    assert not summary["winners"] and len(summary["records"])==1 and summary["mcp_calls"]==1 and not summary["independent_ci_success"]
    receipt={"source_sha256":sha(src),"source_blob":blob(src),"full_index_verified":36,"compact_files_verified":36,"candidate_count":1,"axiom_count":17,"protected_axioms":prot,"diagnostic_lines":pin["diagnostic_lines"],"classification":pin["classification"],"r2_actual_archives_rechecked":True,"parent_replay_sha256":pin["hashes"]["azx-parent-replay.json"],"whole_source_observed":True,"prior_candidate_accepted":False}
(out/"azy-r2-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZY_R2_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
