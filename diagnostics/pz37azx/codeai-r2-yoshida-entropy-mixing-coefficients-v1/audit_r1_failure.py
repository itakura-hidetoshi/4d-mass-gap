#!/usr/bin/env python3
"""Replay AZX R1 actual archives; parser recovery is not semantic proof authority."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZW_CACHE_RECEIPT"])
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
pin=cfg["azx_r1_failure"]
run=read("/actions/runs/"+str(pin["run"]))
job=read("/actions/jobs/"+str(pin["job"]))
assert run["head_sha"]==pin["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s for s in job["steps"]}
for n in ("Bind pack and source pins","Re-evaluate exact AZW parent and all fixed historical actual archives","Verify exact full cache and no-build requested imports","Check exact restored AZW independently certified module","Preserve compact current audit companion"):
    assert steps[n]["conclusion"]=="success",n
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]["conclusion"]=="failure"
def j(z,n): return json.loads(z.read(n))
def pinned(spec,label):
    return archive(label,spec["artifact"],spec["bytes"],spec["digest"],pin["run"],pin["head"],retain=False)
with pinned(pin["full"],"AZX-R1-full.zip") as f, pinned(pin["compact"],"AZX-R1-compact.zip") as c:
    idxraw=c.read("full-evidence-index.json")
    assert sha(idxraw)==pin["index_sha256"]
    idx=json.loads(idxraw)
    assert len(idx)==55 and len({x["path"] for x in idx})==55
    assert set(f.namelist())=={x["path"] for x in idx} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for x in idx:
        raw=f.read(x["path"])
        assert x["included"] and len(raw)==x["bytes"] and sha(raw)==x["sha256"] and c.read(x["path"])==raw
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    assert sha(f.read("fixed-pack.json"))==pin["fixed_pack_sha256"] and blob(f.read("fixed-pack.json"))==pin["pack_blob"]
    assert sha(f.read("azw-parent-replay.json"))==pin["parent_replay_sha256"]
    assert f.read("azw-parent-replay.json")== (out/"azw-parent-replay.json").read_bytes()
    for n,h in cfg["parent_sandbox"]["historical_receipts"].items():
        assert sha(f.read(n))==h and f.read(n)==(out/n).read_bytes()
    raw=f.read("AZX/AZXR1A0/Candidate.lean")
    assert len(raw)==12055 and len(raw.splitlines())==261 and sha(raw)==pin["source_sha256"] and blob(raw)==pin["source_blob"]
    entry=pack["groups"][0]["candidates"][0]
    assert raw==Path(entry["path"]).with_name("r1-observed.lean.txt").read_bytes()
    assert b"4*|beta|*(Count e f" in raw
    std={"Classical.choice","Quot.sound","propext"}
    axrows=0
    for i,digest in enumerate(pin["candidate_sha256"]):
        stem="AZX/AZXR1A"+str(i)+"/"
        candidate=f.read(stem+"Candidate.lean")
        assert sha(candidate)==digest and len(candidate.splitlines())==261
        rawobs=j(f,stem+"mcp-observation-1.json")["result"]
        obs=rawobs["structuredContent"]["result"]
        assert json.loads(rawobs["content"][0]["text"])==obs
        ax={}
        for x in obs["items"]:
            m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",x["message"],re.S)
            if m:
                assert m[1] not in ax
                ax[m[1]]=sorted(t.strip() for t in m[2].split(","))
        cov=j(f,stem+"full-source-evaluation.json")
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,261] and cov["accounted_declarations"]==22 and cov["source_sha256"]==digest
        assert len(ax)==22 and ax=={r["name"]:sorted(r["axioms"]) for r in cov["rows"]}
        axrows+=len(ax)
        assert sum(set(v)==std for v in ax.values())==(14 if i==0 else 16)
        assert sum("sorryAx" in v for v in ax.values())==(8 if i==0 else 6)
        diags=cov["all_diagnostics"]
        expected={(63,"error"),(89,"error"),(90,"error"),(107,"error"),(151,"warning")}
        if i==0: expected.add((73,"error"))
        assert {(x["line"],x["severity"]) for x in diags}==expected and len(diags)==len(expected)
        assert any("unexpected token '|*'" in x["message"] for x in diags)
        if i==0:
            assert any("4 * |beta| = 4 * |beta|" in x["message"] for x in diags if x["line"]==73)
        else:
            tactic=("rfl","simp","aesop","exact?")[i-1]
            assert candidate==raw.replace(b"  rw [p4Q2PZ37AZX_count_symm e f]\n",("  "+tactic+"\n").encode(),1)
        rec=j(f,stem+"receipt.json")
        assert rec["direct_called"] is False and rec["mcp_gate"]=="HOLD" and rec["sha256"]==digest
        plan=j(f,"internal-repair/AZXR1A"+str(i)+"/whole-source-repair-plan.json")
        assert set(plan["classifications"])==set(ax)
    assert axrows==110
    assert sha(f.read("observed-axiom-preservation.json"))==pin["protected_receipt_sha256"]
    protected=j(f,"observed-axiom-preservation.json")
    assert protected["candidate"]=="AZXR1A4" and protected["source_sha256"]==pin["candidate_sha256"][-1]
    assert protected["axioms"]==pin["protected_axioms"] and len(protected["axioms"])==15
    assert all(ax[n]==v and set(v)==std for n,v in protected["axioms"].items())
    tr=j(f,"internal-repair/AZXR1A0/line-73/trials.json")["result"]
    trials=tr["structuredContent"]["items"]
    assert json.loads(tr["content"][0]["text"])["items"]==trials and len(trials)==8
    clean=[x["snippet"] for x in trials if x.get("timed_out") is False and x.get("goals")==[] and isinstance(x.get("diagnostics"),list) and not any(d.get("severity") in ("error","warning") for d in x["diagnostics"] if isinstance(d,dict))]
    assert clean==["rfl","simp","aesop","exact?"]
    assert sha(f.read("summary.json"))==pin["summary_sha256"]
    summary=j(f,"summary.json")
    assert summary["head"]==pin["head"] and summary["baseline_commit"]==pack["baseline_commit"] and summary["baseline_tree_preserved"]
    assert not summary["winners"] and summary["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted"
    assert len(summary["records"])==5 and summary["mcp_calls"]==7 and summary["mcp_client_starts"]==1
    assert pin["classification"]=="epsilon_parser_recovery_not_semantic_authority"
receipt={"head":pin["head"],"run":pin["run"],"job":pin["job"],"source_sha256":pin["source_sha256"],"source_blob":pin["source_blob"],"full_digest":pin["full"]["digest"],"compact_digest":pin["compact"]["digest"],"full_index_verified":55,"compact_files_verified":55,"candidate_count":5,"raw_axiom_observations":110,"protected_axioms":pin["protected_axioms"],"trials":8,"clean_local_trials":4,"global_winners":0,"classification":pin["classification"],"full_original_repeated_in_output":False}
(out/"azx-r1-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZX_R1_ACTUAL_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
