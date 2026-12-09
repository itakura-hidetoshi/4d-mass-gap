#!/usr/bin/env python3
"""Rebind actual AYQ Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYQ_CACHE_RECEIPT"])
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

with archive("AYQ-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYQ-independent.zip",ci["independent_artifact"],566449,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYQ-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYQ-independent-log.zip",16246284793,208051,"493ce3f450c31a005247069eecf20de8a63d112ba42c7f5af7640e3ee1925659",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7614 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="09db0c3c5fa6a2059d9127c1b53662f5239b5427f8653119428a8a44df842292"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AYQ.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AYQ/AYQR1A0/"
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
    assert len(audit)==6 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,193] and cov["accounted_declarations"]==6 and not cov["all_diagnostics"]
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
    # Verify all compact payload bytes against the fixed original's indexed files.
    index=json.loads(s.read("full-evidence-index.json"))
    assert isinstance(index,list) and index
    paths=[x["path"] for x in index]
    assert len(paths)==len(set(paths))
    included=[x for x in index if x["included"] is True]
    assert {x["path"] for x in included}=={name for name in s.namelist() if not name.endswith("/") and name!="full-evidence-index.json"}
    for f in included:
        data=s.read(f["path"])
        assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
    # Preserve the exact full-original reference, not another recursively nested parent archive.
    full=parent["full_original"]
    meta=read("/actions/artifacts/"+str(full["artifact"]))
    assert meta["size_in_bytes"]==full["bytes"] and meta["digest"]=="sha256:"+full["digest"] and not meta["expired"]
    assert meta["workflow_run"]["id"]==parent["run"] and meta["workflow_run"]["head_sha"]==parent["head"]
    assert any(not x["included"] for x in index)
receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":False}
(out/"ayq-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYR_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)

# Replay the complete failed R1 evidence, not a truncated first-error excerpt.
f=cfg["failed_r1"]
run=read("/actions/runs/"+str(f["run"]))
job=read("/actions/jobs/"+str(f["job"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
with archive("AYR-R1-full.zip",f["full_artifact"],f["full_bytes"],f["full_digest"],f["run"],f["head"],retain=False) as original, archive("AYR-R1-compact.zip",f["compact_artifact"],f["compact_bytes"],f["compact_digest"],f["run"],f["head"]) as compact:
    idx=json.loads(compact.read("full-evidence-index.json"))
    assert len(idx)==25 and len({i["path"] for i in idx})==25
    assert set(original.namelist())=={i["path"] for i in idx}
    included=[i for i in idx if i["included"] is True]
    assert len(included)==21 and set(compact.namelist())=={"full-evidence-index.json"}|{i["path"] for i in included}
    for i in idx:
        data=original.read(i["path"])
        assert len(data)==i["bytes"] and sha(data)==i["sha256"],i["path"]
        if i["included"]: assert compact.read(i["path"])==data
    assert original.read("fixed-head.txt").decode().strip()==f["head"]
    assert sha(original.read("fixed-pack.json"))==f["fixed_pack_sha256"]
    for path,digest in f["file_hashes"].items(): assert sha(original.read(path))==digest,path
    pref="AYR/AYRR1A0/"
    old=original.read(pref+"Candidate.lean")
    assert blob(old)==f["source_blob"] and sha(old)==f["source_sha256"] and len(old.splitlines())==364
    cov=json.loads(original.read(pref+"full-source-evaluation.json"))
    rec=json.loads(original.read(pref+"receipt.json"))
    plan=json.loads(original.read("internal-repair/AYRR1A0/whole-source-repair-plan.json"))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,364] and cov["accounted_declarations"]==10
    assert cov["source_sha256"]==f["source_sha256"] and rec["source_head"]==f["head"] and rec["sha256"]==f["source_sha256"]
    assert rec["full_source_evaluation"]==cov and rec["gate_order"]==["real_lean_mcp"] and rec["mcp_called"] and not rec["direct_called"]
    assert rec["mcp_gate"]=="HOLD"
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["source_sha256"]==f["source_sha256"] and plan["scope"]==[1,364]
    assert sorted(plan["classifications"].values())==sorted(["clean"]*3+["direct"]*4+["dependency_obstruction"]*3)
    assert sorted(d["line"] for d in cov["all_diagnostics"] if d["severity"]=="error")==f["diagnostics"]
    assert all(d["severity"]=="error" for d in cov["all_diagnostics"])
    raw=json.loads(original.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
    assert sorted((d["line"],d["severity"],d["message"]) for d in payload["items"] if d["severity"] in ("error","warning"))==sorted((d["line"],d["severity"],d["message"]) for d in cov["all_diagnostics"])
    protected=json.loads(original.read("observed-axiom-preservation.json"))["axioms"]
    assert set(protected)==set(f["protected_names"])
    assert protected=={row["name"]:row["axioms"] for row in cov["rows"] if row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in protected.values())
    # Source-bound exact positional patches: all observed direct diagnostics are accounted for.
    lines=old.decode().splitlines(keepends=True)
    edits=f["patches"]
    assert sorted({x for e in edits for x in e["diagnostic_lines"]})==f["diagnostics"]
    for e in reversed(edits):
        assert "".join(lines[e["start"]-1:e["end"]])==e["before"]
        lines[e["start"]-1:e["end"]]=e["after"].splitlines(keepends=True)
    revised="".join(lines).encode()
    seed=revised
    assert blob(seed)==f["revised_blob"]==cfg["failed_r2"]["source_blob"] and len(seed.splitlines())==f["revised_lines"]
    assert sha(seed)==cfg["failed_r2"]["source_sha256"]
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYR_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(old.decode()))==10 and targets(old.decode())==targets(seed.decode())
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",seed.decode())
    result={"failed_head":f["head"],"failed_run":f["run"],"failed_artifact":f["full_artifact"],"full_archive_sha256":f["full_digest"],"compact_archive_sha256":f["compact_digest"],"full_archive_crc":"PASS","compact_archive_crc":"PASS","full_index_verified":25,"compact_index_verified":21,"full_source_terminal":True,"old_sha256":sha(old),"revised_sha256":sha(seed),"revised_blob":blob(seed),"protected_axioms":protected,"classifications":plan["classifications"],"diagnostics":cov["all_diagnostics"],"patches":edits,"target_contract_preserved":True,"full_original_repeated_in_output":False}
    (out/"ayr-r1-repair-replay.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print("AYR_R1_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps({k:v for k,v in result.items() if k not in ("patches","diagnostics")},sort_keys=True),flush=True)

# Re-evaluate R2 terminal observation and replay its single warning-only edit.
f2=cfg["failed_r2"]
run=read("/actions/runs/"+str(f2["run"]))
job=read("/actions/jobs/"+str(f2["job"]))
assert run["head_sha"]==f2["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f2["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
with archive("AYR-R2-full.zip",f2["full_artifact"],f2["full_bytes"],f2["full_digest"],f2["run"],f2["head"],retain=False) as original, archive("AYR-R2-compact.zip",f2["compact_artifact"],f2["compact_bytes"],f2["compact_digest"],f2["run"],f2["head"]) as compact:
    idx=json.loads(compact.read("full-evidence-index.json"))
    assert len(idx)==23 and len({i["path"] for i in idx})==23
    assert set(original.namelist())=={i["path"] for i in idx}
    included=[i for i in idx if i["included"] is True]
    assert len(included)==18 and set(compact.namelist())=={"full-evidence-index.json"}|{i["path"] for i in included}
    for i in idx:
        data=original.read(i["path"])
        assert len(data)==i["bytes"] and sha(data)==i["sha256"],i["path"]
        if i["included"]: assert compact.read(i["path"])==data
    assert original.read("fixed-head.txt").decode().strip()==f2["head"]
    assert sha(original.read("fixed-pack.json"))==f2["fixed_pack_sha256"]
    for path,digest in f2["file_hashes"].items(): assert sha(original.read(path))==digest,path
    # R1-to-R2 replay is reproduced anew from original bytes in this runner.
    assert json.loads(original.read("ayr-r1-repair-replay.json"))==json.loads((out/"ayr-r1-repair-replay.json").read_text())
    pref="AYR/AYRR2A0/"
    old=original.read(pref+"Candidate.lean")
    assert old==revised and blob(old)==f2["source_blob"] and sha(old)==f2["source_sha256"] and len(old.splitlines())==371
    cov=json.loads(original.read(pref+"full-source-evaluation.json"))
    rec=json.loads(original.read(pref+"receipt.json"))
    plan=json.loads(original.read("internal-repair/AYRR2A0/whole-source-repair-plan.json"))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,371] and cov["accounted_declarations"]==10
    assert cov["source_sha256"]==f2["source_sha256"] and rec["source_head"]==f2["head"] and rec["sha256"]==f2["source_sha256"]
    assert rec["full_source_evaluation"]==cov and rec["gate_order"]==["real_lean_mcp"] and rec["mcp_called"] and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["source_sha256"]==f2["source_sha256"] and plan["scope"]==[1,371]
    assert sorted(plan["classifications"].values())==sorted(["clean"]*9+["warning"])
    diag=cov["all_diagnostics"]
    assert len(diag)==1 and diag[0]["line"]==f2["warning_line"] and diag[0]["severity"]=="warning"
    assert "tactic does nothing" in diag[0]["message"] and "linter.unusedTactic" in diag[0]["message"]
    raw=json.loads(original.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and payload["success"] and not payload["partial"] and not payload["timed_out"]
    assert sorted((d["line"],d["severity"],d["message"]) for d in payload["items"] if d["severity"] in ("error","warning"))==sorted((d["line"],d["severity"],d["message"]) for d in diag)
    protected2=json.loads(original.read("observed-axiom-preservation.json"))["axioms"]
    assert set(protected2)==set(pack["groups"][0]["declarations"])
    assert protected2=={row["name"]:row["axioms"] for row in cov["rows"]}
    assert all(row["status"] in ("AXIOM_OBSERVED_STANDARD_ONLY","DIAGNOSTIC_PRESENT") for row in cov["rows"])
    assert all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in protected2.values())
    assert all(protected2.get(k)==v for k,v in protected.items())
    assert plan["protected_axioms"]==protected2
    lines=old.decode().splitlines(keepends=True)
    pos=f2["warning_line"]-1
    assert lines[pos]==f2["old_tactic"] and old.decode().count(lines[pos])==1
    assert lines[pos].strip().startswith("change ") and lines[pos+1].strip()=="rw [hx]"
    removed=lines.pop(pos)
    revised3="".join(lines).encode()
    seed3=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert revised3==seed3 and blob(seed3)==f2["revised_blob"] and sha(seed3)==f2["revised_sha256"] and len(seed3.splitlines())==f2["revised_lines"]
    assert len(targets(old.decode()))==10 and targets(old.decode())==targets(seed3.decode())
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",seed3.decode())
    result2={"failed_head":f2["head"],"failed_run":f2["run"],"failed_artifact":f2["full_artifact"],"full_archive_sha256":f2["full_digest"],"compact_archive_sha256":f2["compact_digest"],"full_archive_crc":"PASS","compact_archive_crc":"PASS","full_index_verified":23,"compact_index_verified":18,"full_source_terminal":True,"old_sha256":sha(old),"revised_sha256":sha(seed3),"revised_blob":blob(seed3),"protected_axioms":protected2,"classifications":plan["classifications"],"diagnostics":diag,"patch":{"line":pos+1,"before":removed,"after":"","rule":"diagnostic_unused_change_removal"},"target_contract_preserved":True,"full_original_repeated_in_output":False}
    (out/"ayr-r2-repair-replay.json").write_text(json.dumps(result2,sort_keys=True,indent=2)+"\n")
    print("AYR_R2_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps({k:v for k,v in result2.items() if k not in ("patch","diagnostics")},sort_keys=True),flush=True)
