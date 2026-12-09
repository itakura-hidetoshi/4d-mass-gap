#!/usr/bin/env python3
"""Rebind actual AYS Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYS_CACHE_RECEIPT"])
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

with archive("AYS-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYS-independent.zip",ci["independent_artifact"],662523,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYS-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYS-independent-log.zip",16274736348,208335,"ef747fba8100722ca532446e98837c454a61c3d203a10197e5b22472fead64a1",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7621 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="56c8a149a5a2cc62946f736fdf6f46a98516d51d6f843e253f9afbcbb93951e0"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AYS.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AYS/AYSR2A0/"
    assert src==green==s.read(pref+"Candidate.lean")
    assert sha(src)==parent["source_sha256"] and blob(src)==parent["source_blob"]
    assert sha(s.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    rec=json.loads(s.read("GREEN/receipt.json"))
    assert s.read("fixed-head.txt").decode().strip()==parent["head"]
    assert rec["source_head"]==parent["head"] and rec["sha256"]==sha(src)
    assert rec["gate_order"]==["real_lean_mcp","direct_lean","output"]
    assert rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS" and rec["exit_code"]==0
    assert rec["mcp_called"] and rec["direct_called"]
    audit=independent["audit"]
    assert len(audit)==15 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,324] and cov["accounted_declarations"]==15 and not cov["all_diagnostics"]
        assert {r["name"]:r["axioms"] for r in cov["rows"]}==audit
    raw=json.loads(s.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and payload["success"] and not payload["partial"] and not payload["timed_out"]
    assert all(x["severity"]=="info" for x in payload["items"])
    pattern=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    def collect(matches):
        result={}
        for name,axioms in matches:
            if name not in audit: continue
            vals=sorted(x.strip() for x in axioms.split(",") if x.strip())
            if name in result: assert result[name]==vals
            result[name]=vals
        return result
    assert collect(m for item in payload["items"] for m in re.findall(pattern,item["message"]))==audit
    assert collect(re.findall(pattern,s.read(pref+"direct.log").decode()))==audit
    assert collect(re.findall(pattern,log.read("lean-fast.log").decode()))==audit
    # Verify the entire fixed parent archive in this runner, without recursively retaining it.
    index=json.loads(s.read("full-evidence-index.json"))
    assert len(index)==26 and len({x["path"] for x in index})==26
    included=[x for x in index if x["included"] is True]
    assert len(included)==21 and set(s.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    full=parent["full_original"]
    with archive("AYS-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    for name,count in (("ays-r1-repair-replay.json",12),):
        replay=json.loads(s.read(name))
        assert replay["full_source_terminal"] and len(replay["protected_axioms"])==count
        assert all(audit[k]==v for k,v in replay["protected_axioms"].items())

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"ays-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYT_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)

# R1 was incomplete; preserve and re-evaluate the exact historical observation without declaring it terminal.
failed=cfg["failed_r1"]
run=read("/actions/runs/"+str(failed["run"]))
job=read("/actions/jobs/"+str(failed["job"]))
assert run["head_sha"]==failed["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==failed["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
f=failed["full"]; c=failed["compact"]
with archive("AYT-R1-full.zip",f["artifact"],f["bytes"],f["digest"],failed["run"],failed["head"],retain=False) as original, archive("AYT-R1-compact.zip",c["artifact"],c["bytes"],c["digest"],failed["run"],failed["head"]) as compact:
    index=json.loads(compact.read("full-evidence-index.json"))
    included=[x for x in index if x["included"] is True]
    assert len(index)==failed["full_index"]==34 and len({x["path"] for x in index})==34
    assert len(included)==failed["compact_files"]==30
    assert set(original.namelist())=={x["path"] for x in index}
    assert set(compact.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    for item in index:
        data=original.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        if item["included"]: assert compact.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    prefix="AYT/AYTR1A0/"
    seed=original.read(prefix+"Candidate.lean")
    assert sha(seed)==failed["source_sha256"] and blob(seed)==failed["source_blob"]
    assert len(seed.splitlines())==322
    assert original.read("fixed-head.txt").decode().strip()==failed["head"]
    cov=json.loads(original.read(prefix+"full-source-evaluation.json"))
    rec=json.loads(original.read(prefix+"receipt.json"))
    summary=json.loads(original.read("summary.json"))
    assert cov["source_sha256"]==sha(seed) and cov["terminal"] is False and cov["complete"] is False and cov["partial"] is True
    assert cov["observed_scope"]==[1,322] and len(cov["rows"])==22 and cov["accounted_declarations"]==3
    assert sorted(x["line"] for x in cov["all_diagnostics"])==failed["diagnostic_lines"]
    assert all(x["severity"]=="error" and "timeout at `whnf`" in x["message"] for x in cov["all_diagnostics"])
    assert rec["full_source_evaluation"]==cov and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"]
    assert summary["mcp_calls"]==16 and summary["mcp_client_starts"]==1 and not summary["winners"]
    observations=[]
    for i in range(1,17):
        data=original.read(prefix+"mcp-observation-"+str(i)+".json")
        raw=json.loads(data)["result"]
        body=json.loads(raw["content"][0]["text"])
        assert body==raw["structuredContent"]["result"] and body["partial"] is True
        observations.append({"attempt":i,"response_sha256":sha(data),"partial":True,"still_elaborating_lines":body["still_elaborating_lines"]})
    assert body["still_elaborating_lines"]==cov["still_elaborating_lines"]
    replay={"source_sha256":sha(seed),"source_blob":blob(seed),"terminal":False,"observations":len(observations),"observed_responses":observations,"full_index_verified":len(index),"compact_files_verified":len(included),"r1_head":failed["head"],"r1_run":failed["run"],"full_original":f,"compact_original":c,"diagnostics":cov["all_diagnostics"],"full_source_evaluation_sha256":sha(original.read(prefix+"full-source-evaluation.json")),"prior_direct_called":False,"source_edited":False,"full_original_repeated_in_output":False}
(out/"ayt-r1-observation-replay.json").write_text(json.dumps(replay,sort_keys=True,indent=2)+"\n")
print("AYT_R1_INCOMPLETE_OBSERVATION_REPLAY_SUCCESS",json.dumps(replay,sort_keys=True),flush=True)

# R2 is terminal, unlike R1. Replay complete historical diagnostics and the exact six-position patch.
r1_seed=seed
failed=cfg["failed_r2"]
run=read("/actions/runs/"+str(failed["run"]))
job=read("/actions/jobs/"+str(failed["job"]))
assert run["head_sha"]==failed["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==failed["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
f=failed["full"]; c=failed["compact"]
with archive("AYT-R2-full.zip",f["artifact"],f["bytes"],f["digest"],failed["run"],failed["head"],retain=False) as original, archive("AYT-R2-compact.zip",c["artifact"],c["bytes"],c["digest"],failed["run"],failed["head"]) as compact:
    index=json.loads(compact.read("full-evidence-index.json"))
    included=[x for x in index if x["included"] is True]
    assert len(index)==failed["full_index"]==41 and len({x["path"] for x in index})==41
    assert len(included)==failed["compact_files"]==36
    assert set(original.namelist())=={x["path"] for x in index}
    assert set(compact.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    for item in index:
        data=original.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        if item["included"]: assert compact.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    prefix="AYT/AYTR2A0/"
    seed=original.read(prefix+"Candidate.lean")
    assert seed==r1_seed and sha(seed)==failed["source_sha256"] and blob(seed)==failed["source_blob"]
    assert len(seed.splitlines())==322
    assert original.read("fixed-head.txt").decode().strip()==failed["head"]
    fixed_evidence={prefix+"full-source-evaluation.json":"coverage_sha256",prefix+"receipt.json":"receipt_sha256","internal-repair/AYTR2A0/whole-source-repair-plan.json":"repair_plan_sha256","observed-axiom-preservation.json":"protected_sha256",prefix+"mcp-observation-19.json":"terminal_response_sha256"}
    for name,key in fixed_evidence.items(): assert sha(original.read(name))==failed[key]
    cov=json.loads(original.read(prefix+"full-source-evaluation.json"))
    rec=json.loads(original.read(prefix+"receipt.json"))
    summary=json.loads(original.read("summary.json"))
    plan=json.loads(original.read("internal-repair/AYTR2A0/whole-source-repair-plan.json"))
    protected=json.loads(original.read("observed-axiom-preservation.json"))["axioms"]
    assert cov["source_sha256"]==sha(seed) and cov["terminal"] is True and cov["complete"] is True and cov["partial"] is False
    assert cov["observed_scope"]==[1,322] and cov["accounted_declarations"]==22 and len(cov["rows"])==22
    assert cov["still_elaborating_lines"] is None and cov["last_audit_line"]==322
    assert sorted(x["line"] for x in cov["all_diagnostics"])==failed["diagnostic_lines"]
    assert all(x["severity"]=="error" and ("timeout at `whnf`" in x["message"] or "timeout at `isDefEq`" in x["message"]) for x in cov["all_diagnostics"])
    assert rec["full_source_evaluation"]==cov and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"]
    assert summary["mcp_calls"]==19 and summary["mcp_client_starts"]==1 and not summary["winners"]
    assert plan["scope"]==[1,322] and plan["source_sha256"]==sha(seed) and plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"]
    assert plan["protected_axioms"]==protected and len(protected)==failed["protected_count"]==15
    classes=plan["classifications"]
    from collections import Counter
    assert Counter(classes.values())=={"clean":15,"direct":6,"dependency_obstruction":1}
    assert {r["name"] for r in cov["rows"]}==set(classes)==set(pack["groups"][0]["declarations"])
    assert {r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}==protected
    assert all(set(a)=={"Classical.choice","Quot.sound","propext"} for a in protected.values())
    assert classes["MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_local_oscillation"]=="dependency_obstruction"
    obs=[]
    for i in range(1,20):
        data=original.read(prefix+"mcp-observation-"+str(i)+".json")
        raw=json.loads(data)["result"]
        body=json.loads(raw["content"][0]["text"])
        assert body==raw["structuredContent"]["result"] and body["partial"]==(i<19)
        obs.append({"attempt":i,"response_sha256":sha(data),"partial":body["partial"],"still_elaborating_lines":body["still_elaborating_lines"]})
    assert body["partial"] is False and body["timed_out"] is False and body["success"] is False and body["still_elaborating_lines"] is None
    raw_diagnostics=[dict(x,origin="real_lean_mcp") for x in body["items"] if x["severity"] in ("error","warning")]
    assert raw_diagnostics==cov["all_diagnostics"]
    ax={}
    # Reconstruct the full AYT axiom inventory from the terminal raw response.
    for item in body["items"]:
        for name,axioms in re.findall(pattern,item["message"]):
            if name not in classes: continue
            vals=sorted(x.strip() for x in axioms.split(",") if x.strip())
            if name in ax: assert ax[name]==vals
            ax[name]=vals
    assert ax=={r["name"]:r["axioms"] for r in cov["rows"]}
    patch=failed["repair"]
    old=patch["before"]; new=patch["after"]
    text0=seed.decode()
    actual=[i for i,l in enumerate(text0.splitlines(),1) if l==old.splitlines()[1]]
    assert actual==failed["diagnostic_lines"] and text0.count(old)==6
    assert all(text0.splitlines()[i-2]==old.splitlines()[0] for i in actual)
    assert "(p4Q2PZ37AYF_weight_cont beta D).comp\n      ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))" in text0
    patched=text0.replace(old,new)
    revised=patched.encode()
    assert patched.replace(new,old)==text0
    assert len(revised)==patch["revised_bytes"] and len(revised.splitlines())==patch["revised_lines"] and sha(revised)==patch["revised_sha256"] and blob(revised)==patch["revised_blob"]
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYT_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(text0))==22 and targets(text0)==targets(patched)
    assert re.findall(r"(?m)^(?:import|#print axioms) .*?$",text0)==re.findall(r"(?m)^(?:import|#print axioms) .*?$",patched)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",patched)
    r2_replay={"source_sha256":sha(seed),"source_blob":blob(seed),"terminal":True,"observations":len(obs),"observed_responses":obs,"full_index_verified":len(index),"compact_files_verified":len(included),"r2_head":failed["head"],"r2_run":failed["run"],"full_original":f,"compact_original":c,"classifications":classes,"diagnostics":cov["all_diagnostics"],"protected_axioms":protected,"patch":patch,"diagnostic_lines":actual,"revised_sha256":sha(revised),"revised_blob":blob(revised),"target_contract_preserved":True,"full_original_repeated_in_output":False}
(out/"ayt-r2-repair-replay.json").write_text(json.dumps(r2_replay,sort_keys=True,indent=2)+"\n")
print("AYT_R2_TERMINAL_REPAIR_REPLAY_SUCCESS",json.dumps(r2_replay,sort_keys=True),flush=True)

# Rebind R3 terminal observation and exact one-line definition unfolding.
r3_reconstructed=revised
r2_protected=protected
failed=cfg["failed_r3"]
run=read("/actions/runs/"+str(failed["run"]))
job=read("/actions/jobs/"+str(failed["job"]))
assert run["head_sha"]==failed["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==failed["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
f=failed["full"]; c=failed["compact"]
with archive("AYT-R3-full.zip",f["artifact"],f["bytes"],f["digest"],failed["run"],failed["head"],retain=False) as original, archive("AYT-R3-compact.zip",c["artifact"],c["bytes"],c["digest"],failed["run"],failed["head"]) as compact:
    index=json.loads(compact.read("full-evidence-index.json"))
    included=[x for x in index if x["included"] is True]
    assert len(index)==failed["full_index"]==25 and len({x["path"] for x in index})==25
    assert len(included)==failed["compact_files"]==19
    assert set(original.namelist())=={x["path"] for x in index}
    assert set(compact.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    for item in index:
        data=original.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        if item["included"]: assert compact.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    prefix="AYT/AYTR3A0/"
    seed=original.read(prefix+"Candidate.lean")
    assert seed==r3_reconstructed and sha(seed)==failed["source_sha256"] and blob(seed)==failed["source_blob"] and len(seed.splitlines())==346
    assert original.read("fixed-head.txt").decode().strip()==failed["head"]
    fixed_evidence={prefix+"full-source-evaluation.json":"coverage_sha256",prefix+"receipt.json":"receipt_sha256","internal-repair/AYTR3A0/whole-source-repair-plan.json":"repair_plan_sha256","observed-axiom-preservation.json":"protected_sha256",prefix+"mcp-observation-1.json":"terminal_response_sha256"}
    for name,key in fixed_evidence.items(): assert sha(original.read(name))==failed[key]
    cov=json.loads(original.read(prefix+"full-source-evaluation.json"))
    rec=json.loads(original.read(prefix+"receipt.json"))
    summary=json.loads(original.read("summary.json"))
    plan=json.loads(original.read("internal-repair/AYTR3A0/whole-source-repair-plan.json"))
    protected=json.loads(original.read("observed-axiom-preservation.json"))["axioms"]
    assert cov["source_sha256"]==sha(seed) and cov["terminal"] is True and cov["complete"] is True and cov["partial"] is False
    assert cov["observed_scope"]==[1,346] and cov["accounted_declarations"]==len(cov["rows"])==22 and cov["last_audit_line"]==346 and cov["still_elaborating_lines"] is None
    assert len(cov["all_diagnostics"])==1
    diag=cov["all_diagnostics"][0]
    assert diag["line"]==159 and diag["severity"]=="error" and "unsolvedGoals" in diag["lean_tags"]
    assert "Av D (W beta D) A" in diag["message"] and "∫ (x : ↥D → ↥G), W beta D (Patch D A x) ∂H D" in diag["message"]
    assert rec["full_source_evaluation"]==cov and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"]
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1 and not summary["winners"]
    assert plan["scope"]==[1,346] and plan["source_sha256"]==sha(seed) and plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"]
    assert plan["protected_axioms"]==protected and len(protected)==failed["protected_count"]==21
    classes=plan["classifications"]
    assert Counter(classes.values())=={"clean":21,"direct":1}
    assert classes["MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_law_observable"]=="direct"
    assert {r["name"] for r in cov["rows"]}==set(classes)==set(pack["groups"][0]["declarations"])
    assert {r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}==protected
    assert all(set(a)=={"Classical.choice","Quot.sound","propext"} for a in protected.values()) and all(protected.get(k)==v for k,v in r2_protected.items())
    raw=json.loads(original.read(prefix+"mcp-observation-1.json"))["result"]
    body=json.loads(raw["content"][0]["text"])
    assert body==raw["structuredContent"]["result"] and body["partial"] is False and body["timed_out"] is False and body["success"] is False and body["still_elaborating_lines"] is None
    assert [dict(x,origin="real_lean_mcp") for x in body["items"] if x["severity"] in ("error","warning")]==cov["all_diagnostics"]
    ax={}
    for item in body["items"]:
        for name,axioms in re.findall(pattern,item["message"]):
            if name not in classes: continue
            vals=sorted(x.strip() for x in axioms.split(",") if x.strip())
            if name in ax: assert ax[name]==vals
            ax[name]=vals
    assert ax=={r["name"]:r["axioms"] for r in cov["rows"]}
    patch=failed["repair"]
    definition=Path(patch["source_definition_path"]).read_bytes()
    assert blob(definition)==patch["source_definition_blob"]
    assert "def p4Q2PZ37AYF_average (D : Finset IE) (f : InfCfg → ℝ) (A : InfCfg) : ℝ :=\n  ∫ x, f (IPatch D A x) ∂DH D" in definition.decode()
    old=patch["before"]; new=patch["after"]
    text0=seed.decode()
    assert text0.count(old)==1 and text0.splitlines()[158].endswith(":= by")
    start=text0.index("theorem p4Q2PZ37AYT_law_observable ")
    end=text0.index("\ndef p4Q2PZ37AYT_remainder ",start)
    assert start<text0.index(old)<end
    patched=text0.replace(old,new,1)
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert patched.encode()==revised and patched.replace(new,old,1)==text0
    assert len(revised)==patch["revised_bytes"] and len(revised.splitlines())==patch["revised_lines"] and sha(revised)==patch["revised_sha256"] and blob(revised)==patch["revised_blob"]
    assert len(targets(text0))==22 and targets(text0)==targets(patched)
    assert re.findall(r"(?m)^(?:import|#print axioms) .*?$",text0)==re.findall(r"(?m)^(?:import|#print axioms) .*?$",patched)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",patched)
    r3_replay={"source_sha256":sha(seed),"source_blob":blob(seed),"terminal":True,"observations":1,"full_index_verified":len(index),"compact_files_verified":len(included),"r3_head":failed["head"],"r3_run":failed["run"],"full_original":f,"compact_original":c,"classifications":classes,"diagnostics":cov["all_diagnostics"],"protected_axioms":protected,"patch":patch,"revised_sha256":sha(revised),"revised_blob":blob(revised),"target_contract_preserved":True,"full_original_repeated_in_output":False}
(out/"ayt-r3-repair-replay.json").write_text(json.dumps(r3_replay,sort_keys=True,indent=2)+"\n")
print("AYT_R3_TERMINAL_REPAIR_REPLAY_SUCCESS",json.dumps(r3_replay,sort_keys=True),flush=True)
