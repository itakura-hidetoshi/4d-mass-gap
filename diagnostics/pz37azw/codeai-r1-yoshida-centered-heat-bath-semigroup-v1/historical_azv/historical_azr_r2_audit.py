#!/usr/bin/env python3
"""Rebind actual AZQ Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZQ_CACHE_RECEIPT"])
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
    assert len(nested)==4
    for n in nested:
        with zipfile.ZipFile(io.BytesIO(full.read(n))) as nz: assert nz.testzip() is None
    return {"full_index_verified":total,"compact_files_verified":kept,"nested_crc":len(nested)}

# AZR R1 failure is an infrastructure failure, not a Lean diagnostic.
infra=cfg["azr_r1_infrastructure_failure"]
oldrun=read("/actions/runs/"+str(infra["run"]))
oldjob=read("/actions/jobs/"+str(infra["job"]))
assert oldrun["head_sha"]==infra["head"] and oldrun["status"]=="completed" and oldrun["conclusion"]=="failure"
assert oldjob["run_id"]==infra["run"] and oldjob["status"]=="completed" and oldjob["conclusion"]=="failure"
steps={x["number"]:x for x in oldjob["steps"]}
assert steps[8]["name"]==infra["failed_step_name"] and steps[8]["conclusion"]=="failure"
assert steps[14]["conclusion"]=="skipped" and steps[7]["conclusion"]=="success"
assert steps[16]["conclusion"]==steps[18]["conclusion"]=="success"
with archive("AZR-R1-full.zip",infra["full"]["artifact"],infra["full"]["bytes"],infra["full"]["digest"],infra["run"],infra["head"],retain=False) as rf, \
     archive("AZR-R1-compact.zip",infra["compact"]["artifact"],infra["compact"]["bytes"],infra["compact"]["digest"],infra["run"],infra["head"],retain=False) as rc:
    ri=exact_index(rf,rc,infra["full_index"],infra["compact_entries"])
    assert rf.read("fixed-head.txt").decode().strip()==infra["head"]
    oldpack=rf.read("fixed-pack.json")
    assert sha(oldpack)==infra["fixed_pack_sha256"]
    oldentry=json.loads(oldpack)["groups"][0]["candidates"][0]
    newentry=pack["groups"][0]["candidates"][0]
    assert oldentry["blob"]==newentry["blob"]==infra["candidate_blob"]
    assert blob(Path(newentry["path"]).read_bytes())==infra["candidate_blob"]
    assert not any(n.startswith(("AZR/","GREEN/")) for n in rf.namelist())
    for n,digest in (("azq-r1-repair-replay.json",parent["r1_replay_sha256"]),("azo-r1-repair-replay.json",cfg["ancestor_prior_semantic_failure"]["replay_sha256"]),("azp-parent-replay.json",parent["azp_replay_sha256"])):
        assert sha(rf.read(n))==digest
    (out/"azr-r1-infrastructure-replay.json").write_text(json.dumps({**ri,"head":infra["head"],"run":infra["run"],"job":infra["job"],"failed_step":8,"lean_mcp_evaluation":"not_run","fixed_pack_sha256":sha(oldpack),"candidate_blob":infra["candidate_blob"],"source_candidate_unchanged":True,"actual_archives_rechecked":True,"failure_class":infra["failure_class"]},sort_keys=True,indent=2)+"\n")
    print("AZR_R1_INFRASTRUCTURE_FAILURE_ARCHIVES_REPLAYED",json.dumps(ri,sort_keys=True),flush=True)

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

def failure_replay(stage,prior,prefix,replay,counts,expected_indices):
    run=read("/actions/runs/"+str(prior["run"]))
    job=read("/actions/jobs/"+str(prior["job"]))
    assert run["head_sha"]==prior["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
    assert job["run_id"]==prior["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
    full=prior["full"]; compact=prior["compact"]
    with archive(stage+"-historical-full.zip",full["artifact"],full["bytes"],full["digest"],prior["run"],prior["head"],retain=False) as f, \
         archive(stage+"-historical-compact.zip",compact["artifact"],compact["bytes"],compact["digest"],prior["run"],prior["head"],retain=False) as l:
        checked=exact_index(f,l,*expected_indices)
        assert f.read("fixed-head.txt").decode().strip()==prior["head"]
        src=f.read(prefix+"Candidate.lean")
        assert blob(src)==prior["source_blob"] and sha(src)==prior["source_sha256"]
        cov=j(f,prefix+"full-source-evaluation.json")
        obs=raw_observation(f,prefix+"mcp-observation-1.json")
        assert cov["terminal"] and cov["complete"] and cov["source_sha256"]==sha(src)
        assert obs["success"] is False and obs["partial"] is False
        from collections import Counter
        diag=lambda x:(x["severity"],x["message"],x["line"],x["column"])
        assert Counter(map(diag,cov["all_diagnostics"]))==Counter(diag(x) for x in obs["items"] if x["severity"] in ("error","warning"))
        assert sum(x["severity"]=="error" for x in cov["all_diagnostics"])==counts[0]
        assert sum(x["severity"]=="warning" for x in cov["all_diagnostics"])==counts[1]
        ax=raw_axioms(obs)
        assert ax==coverage_axioms(cov)
        preserved=j(f,"observed-axiom-preservation.json")["axioms"]
        assert len(preserved)==counts[2] and preserved==replay["protected_axioms"]
        assert all(set(v)==standard and sorted(v)==ax[k] for k,v in preserved.items())
        rec=j(f,prefix+"receipt.json")
        assert rec["status"]=="MCP_OBSTRUCTION" and rec["direct_called"] is False
        assert rec["source_promoted"] is False and rec["memory_promoted"] is False
        assert replay["head"]==prior["head"] and replay["run"]==prior["run"] and replay["job"]==prior["job"] and replay["terminal"]
        if stage=="AZQ":
            assert len(j(f,"internal-obstructions.json"))==25
            for n,digest in prior["hashes"].items(): assert sha(f.read(n))==digest
            assert replay["source_blob"]==blob(src) and replay["source_sha256"]==sha(src)
            revised,count=re.subn(r"LTwo (?=mu\b|rho\b|\(Single beta S A\))","Lp ℝ (2 : ℝ≥0∞) ",src.decode())
            assert count==10 and revised.count("_ = _ := Finset.sum_coe_sort S _")==1
            revised=revised.replace("_ = _ := Finset.sum_coe_sort S _","_ = _ := Finset.sum_coe_sort S (fun e : IE => ∫ U, BV beta {e} f U ∂Single beta S A)",1)
            assert revised.encode()==Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
            assert replay["seed_blob"]==blob(revised.encode()) and replay["seed_sha256"]==sha(revised.encode())
        else:
            # lean_multi_attempt has a distinct, directly structured items payload.
            # Do not change the strict full-source observation decoder.
            infra=cfg["azr_r1_infrastructure_failure"]
            trial_bytes=f.read(infra["trial_path"])
            assert sha(trial_bytes)==infra["trial_sha256"]
            raw=json.loads(trial_bytes)["result"]
            assert raw["isError"] is False
            structured=raw["structuredContent"]
            assert set(structured)=={"items"} and json.loads(raw["content"][0]["text"])==structured
            try:
                raw_observation(f,infra["trial_path"])
            except KeyError as exc:
                assert exc.args==("result",)
            else:
                raise AssertionError("historical AZR R1 decoder failure did not reproduce")
            trials=structured["items"]
            assert [x["snippet"] for x in trials]==["assumption","rfl","simp","aesop","omega","exact?","positivity","fun_prop"]
            assert all(type(x["timed_out"]) is bool and isinstance(x["goals"],list) and isinstance(x["diagnostics"],list) for x in trials)
            (out/"azr-r1-decoder-replay.json").write_text(json.dumps({"trial_sha256":sha(trial_bytes),"old_decoder_reproduced":True,"old_error":"KeyError: 'result'","structured_text_equal":True,"trial_count":len(trials),"unsuccessful_count":sum(bool(x["goals"] or x["timed_out"] or any(y.get("severity")=="error" for y in x["diagnostics"])) for x in trials),"source_candidate_unchanged":True},sort_keys=True,indent=2)+"\n")
            assert len(trials)==8 and all(x.get("goals") or x.get("timed_out") or any(y.get("severity")=="error" for y in x.get("diagnostics",[])) for x in trials)
            revised=Path("MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonDyadicMomentPoincareV5_PZ37AZO.lean").read_bytes()
            assert replay["old_blob"]==blob(src) and replay["revised_blob"]==blob(revised) and replay["revised_sha256"]==sha(revised)
        return {**checked,"run":prior["run"],"job":prior["job"],"source_blob":blob(src),"errors":counts[0],"warnings":counts[1],"protected_axioms":preserved,"actual_archives_rechecked":True}

full=parent["full_original"]
with archive("AZQ-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as f, \
     archive("AZQ-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
     archive("AZQ-independent.zip",ci["independent_artifact"],604210,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
     archive("AZQ-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
     archive("AZQ-independent-log.zip",16503616731,213253,"09dbfec149d2bf3fa3c7610e7473bef4f32a9720acd760d140f8de1779fac4cf",ci["independent_run"],ci["formal_head"]) as log:
    checked=exact_index(f,s,26,22)
    pub=j(p,"published-receipt.json"); verified=j(p,"verified-receipt.json"); independent=j(d,"receipt.json")
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]=="a5369fc66d1a81b671b43d16e85a751e938207064b844c7cf86d70dd73211782"
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]=="ecd4bb9a655b66205dba8d9b87b26679413cc639e8a08409bbeab6c231e2bd85"
    assert sha(d.read("receipt.json"))==parent["independent_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items()) and all(pub[k]==v for k,v in independent.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7695 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    assert pub["run_id"]==ci["independent_run"] and pub["independent_job_id"]==ci["independent_job"] and pub["artifact_id"]==ci["independent_artifact"] and pub["artifact_digest"]==ci["independent_digest"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+x["path"] for x in independent["files"]}
    for x in independent["files"]:
        data=d.read("delta/"+x["path"])
        assert len(data)==x["size"] and sha(data)==x["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    audit=independent["audit"]
    assert len(audit)==21 and all(set(a)==standard for a in audit.values())
    assert f.read("fixed-head.txt").decode().strip()==parent["head"]
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    prefix="AZQ/AZQR2A0/"
    assert src==s.read("GREEN/AZQ.lean")==s.read(prefix+"Candidate.lean")
    assert blob(src)==parent["source_blob"] and sha(src)==parent["source_sha256"]
    assert sha(s.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    green=j(s,"GREEN/receipt.json")
    assert green["gate_order"]==["real_lean_mcp","direct_lean","output"] and green["mcp_gate"]==green["direct_gate"]=="SUCCESS"
    assert green["sha256"]==sha(src) and green["blob"]==blob(src) and green["source_head"]==parent["head"]
    for name in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=j(s,prefix+name)
        assert cov["terminal"] and cov["complete"] and cov["source_sha256"]==sha(src) and not cov["all_diagnostics"]
        assert coverage_axioms(cov)==audit
    obs=raw_observation(s,prefix+"mcp-observation-1.json")
    assert obs["success"] is True and obs["partial"] is False and raw_axioms(obs)==audit
    logtext=log.read("lean-fast.log").decode()
    logax={m[1]:sorted(y.strip() for y in m[2].split(",")) for m in re.finditer(r"'(MGAP4D\.MathlibAnalytic\.p4Q2PZ37AZQ_\w+)' depends on axioms: \[(.*?)\]",logtext)}
    assert logax==audit
    assert sha(s.read("azq-r1-repair-replay.json"))==parent["r1_replay_sha256"]
    assert sha(s.read("azo-r1-repair-replay.json"))==cfg["ancestor_prior_semantic_failure"]["replay_sha256"]
    assert sha(s.read("azp-parent-replay.json"))==parent["azp_replay_sha256"]
    priorq=j(s,"azq-r1-repair-replay.json"); prioro=j(s,"azo-r1-repair-replay.json")
    assert all(audit[k]==v for k,v in priorq["protected_axioms"].items())
    for name in ("azq-r1-repair-replay.json","azo-r1-repair-replay.json","azp-parent-replay.json"):
        (out/name).write_bytes(s.read(name))
    qcheck=failure_replay("AZQ",cfg["azq_r1_failure"],"AZQ/AZQR1A0/",priorq,(45,8,3),(22,18))
    ocheck=failure_replay("AZO",cfg["ancestor_prior_semantic_failure"],"AZO/AZOR1A0/",prioro,(2,0,6),(24,20))
receipt={**checked,"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"parent_r1_replay_sha256":parent["r1_replay_sha256"],"ancestor_prior_replay_sha256":cfg["ancestor_prior_semantic_failure"]["replay_sha256"],"parent_r1_actual_replay":qcheck,"ancestor_actual_replay":ocheck,"full_original_repeated_in_output":False}
(out/"azq-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZQ_PARENT_AND_HISTORICAL_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
