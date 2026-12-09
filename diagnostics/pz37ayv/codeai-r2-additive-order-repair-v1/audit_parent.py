#!/usr/bin/env python3
"""Rebind actual AYU Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYU_CACHE_RECEIPT"])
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

with archive("AYU-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYU-independent.zip",ci["independent_artifact"],598975,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYU-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYU-independent-log.zip",16332528091,209189,"686be92d2d51109a273d71b27cf2c5b88e8882cf545d6c7ceca197640b47ebd8",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7628 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="a838a8c3969a62633e900758037946b6bba857aa65586ab13c5c578669ba09b4"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AYU.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AYU/AYUR1A0/"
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
    assert len(audit)==21 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,290] and cov["accounted_declarations"]==21 and not cov["all_diagnostics"]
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
    assert len(index)==24 and len({x["path"] for x in index})==24
    included=[x for x in index if x["included"] is True]
    assert len(included)==20 and set(s.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    full=parent["full_original"]
    with archive("AYU-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="1641c0ac3131927d28468b6cbeeac941e106e500"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AYU":sha(src)} and len(summary["records"])==1
    assert summary["records"][0]["sha256"]==sha(src) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert len(trans)==1 and trans[0]["candidate"]=="AYUR1A0" and trans[0]["source_sha256"]==sha(src)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prev=json.loads(s.read("ayt-parent-replay.json"))
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="653293203cd33711a434eb26a67f5f6c0ce647e0"
    assert prev["axiom_count"]==22 and len(prev["parent_axioms"])==22 and prev["verified_files"]==8
    assert prev["full_index_verified"]==30 and prev["compact_files_verified"]==23
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"ayu-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYV_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)

def ayv_targets(t):
    # Handle equation-style recursive definitions as well as := declarations.
    starts=list(re.finditer(r"(?m)^(?:def|theorem) p4Q2PZ37AYV_\w+",t))
    return [re.split(r"\s*:=|\n  \|",t[m.start():starts[i+1].start() if i+1<len(starts) else len(t)],maxsplit=1)[0] for i,m in enumerate(starts)]

# Replay the exact R1 terminal observation and the two diagnostic-bound repairs.
failed=cfg["failed_r1"]
run=read("/actions/runs/"+str(failed["run"]))
job=read("/actions/jobs/"+str(failed["job"]))
assert run["head_sha"]==failed["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==failed["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
f=failed["full"]; c=failed["compact"]
with archive("AYV-R1-full.zip",f["artifact"],f["bytes"],f["digest"],failed["run"],failed["head"],retain=False) as original, archive("AYV-R1-compact.zip",c["artifact"],c["bytes"],c["digest"],failed["run"],failed["head"]) as compact:
    index=json.loads(compact.read("full-evidence-index.json"))
    included=[x for x in index if x["included"] is True]
    assert len(index)==failed["full_index"]==21 and len({x["path"] for x in index})==21
    assert len(included)==failed["compact_files"]==17
    assert set(original.namelist())=={x["path"] for x in index}
    assert set(compact.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    for item in index:
        data=original.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        if item["included"]: assert compact.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    prefix="AYV/AYVR1A0/"
    seed=original.read(prefix+"Candidate.lean")
    assert sha(seed)==failed["source_sha256"] and blob(seed)==failed["source_blob"] and len(seed.splitlines())==292
    assert original.read("fixed-head.txt").decode().strip()==failed["head"]
    fixed_evidence={prefix+"full-source-evaluation.json":"coverage_sha256",prefix+"receipt.json":"receipt_sha256","internal-repair/AYVR1A0/whole-source-repair-plan.json":"repair_plan_sha256","observed-axiom-preservation.json":"protected_sha256",prefix+"mcp-observation-1.json":"terminal_response_sha256","fixed-pack.json":"fixed_pack_sha256"}
    for name,key in fixed_evidence.items(): assert sha(original.read(name))==failed[key]
    cov=json.loads(original.read(prefix+"full-source-evaluation.json"))
    rec=json.loads(original.read(prefix+"receipt.json"))
    summary=json.loads(original.read("summary.json"))
    plan=json.loads(original.read("internal-repair/AYVR1A0/whole-source-repair-plan.json"))
    protected=json.loads(original.read("observed-axiom-preservation.json"))["axioms"]
    assert cov["source_sha256"]==sha(seed) and cov["terminal"] is True and cov["complete"] is True and cov["partial"] is False
    assert cov["observed_scope"]==[1,292] and cov["accounted_declarations"]==len(cov["rows"])==22 and cov["last_audit_line"]==292 and cov["still_elaborating_lines"] is None
    assert len(cov["all_diagnostics"])==2
    byline={x["line"]:x for x in cov["all_diagnostics"]}
    assert sorted(byline)==failed["diagnostic_lines"]==[215,263]
    assert byline[215]["severity"]=="error" and "Type mismatch" in byline[215]["message"] and "add_le_add_left hstep" in byline[215]["message"]
    assert byline[263]["severity"]=="warning" and "Used " in byline[263]["message"] and "unnecessarySeqFocus" in byline[263]["message"]
    assert rec["full_source_evaluation"]==cov and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"]
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1 and not summary["winners"]
    assert plan["scope"]==[1,292] and plan["source_sha256"]==sha(seed) and plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"]
    assert plan["protected_axioms"]==protected and len(protected)==failed["protected_count"]==20
    classes=plan["classifications"]
    from collections import Counter
    assert Counter(classes.values())=={"clean":19,"direct":1,"warning":1,"dependency_obstruction":1}
    assert classes["MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_comparison_iter"]=="direct"
    assert classes["MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_spatial_comparison"]=="dependency_obstruction"
    assert classes["MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_event_telescope"]=="warning"
    assert {r["name"] for r in cov["rows"]}==set(classes)==set(pack["groups"][0]["declarations"])
    assert {r["name"]:r["axioms"] for r in cov["rows"] if classes[r["name"]] in ("clean","warning")}==protected
    assert all(set(a)=={"Classical.choice","Quot.sound","propext"} for a in protected.values())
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
    patch=failed["repair"]; text0=seed.decode(); patched=text0
    assert [p["line"] for p in patch["patches"]]==failed["diagnostic_lines"]
    for p in patch["patches"]:
        assert text0.splitlines(keepends=True)[p["line"]-1]==p["before"]
        assert patched.count(p["before"])==1 and p["before"]!=p["after"]
        patched=patched.replace(p["before"],p["after"],1)
    reverse=patched
    for p in reversed(patch["patches"]):
        assert reverse.count(p["after"])==1
        reverse=reverse.replace(p["after"],p["before"],1)
    assert reverse==text0
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert patched.encode()==revised
    assert len(revised)==patch["revised_bytes"] and len(revised.splitlines())==patch["revised_lines"] and sha(revised)==patch["revised_sha256"] and blob(revised)==patch["revised_blob"]
    assert len(ayv_targets(text0))==22 and ayv_targets(text0)==ayv_targets(patched)
    assert re.findall(r"(?m)^(?:import|#print axioms) .*?$",text0)==re.findall(r"(?m)^(?:import|#print axioms) .*?$",patched)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",patched)
    replay={"source_sha256":sha(seed),"source_blob":blob(seed),"terminal":True,"observations":1,"full_index_verified":len(index),"compact_files_verified":len(included),"r1_head":failed["head"],"r1_run":failed["run"],"full_original":f,"compact_original":c,"classifications":classes,"diagnostics":cov["all_diagnostics"],"protected_axioms":protected,"patch":patch,"revised_sha256":sha(revised),"revised_blob":blob(revised),"target_contract_preserved":True,"full_original_repeated_in_output":False}
(out/"ayv-r1-repair-replay.json").write_text(json.dumps(replay,sort_keys=True,indent=2)+"\n")
print("AYV_R1_TERMINAL_REPAIR_REPLAY_SUCCESS",json.dumps(replay,sort_keys=True),flush=True)
