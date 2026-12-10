#!/usr/bin/env python3
"""Rebind actual AYW Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYW_CACHE_RECEIPT"])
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

with archive("AYW-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYW-independent.zip",ci["independent_artifact"],528583,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYW-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYW-independent-log.zip",16344444964,209708,"ca543e01fa24f9864b0d3267b9b0d789020b3022212cf1f677167fd8819abb47",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7636 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="8a6bfda1e825f7d785df76cf03b17a06dfe57d4bdba2d8ab97a836dd98fb40a4"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AYW.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AYW/AYWR3A0/"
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
    assert len(audit)==28 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,327] and cov["accounted_declarations"]==28 and not cov["all_diagnostics"]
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
    assert len(index)==32 and len({x["path"] for x in index})==32
    included=[x for x in index if x["included"] is True]
    assert len(included)==25 and set(s.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    full=parent["full_original"]
    with archive("AYW-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="caf10f5019054da79e7e31a75c650797346f7f3f"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AYW":sha(src)} and len(summary["records"])==1
    assert summary["records"][0]["sha256"]==sha(src) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert len(trans)==1 and trans[0]["candidate"]=="AYWR3A0" and trans[0]["source_sha256"]==sha(src)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    repair_raw=s.read("ayw-r2b-repair-replay.json")
    assert sha(repair_raw)=="4740b89a73ed7f6e82b2c7e3e12c6f2c58f5eaa92cb1fe4aeca6d84cc1fee46d"
    repair=json.loads(repair_raw)
    assert repair["target_contract_preserved"] is True and repair["terminal"] is True and len(repair["protected_axioms"])==27
    assert repair["revised_sha256"]==sha(src) and repair["revised_blob"]==blob(src)
    assert all(audit.get(k)==v for k,v in repair["protected_axioms"].items())
    r1raw=s.read("ayw-r1-repair-replay.json")
    r2raw=s.read("ayw-r2-harness-replay.json")
    contractraw=s.read("contract-boundary-regression.json")
    assert sha(r1raw)=="3e15d027b6afb8c169629739e677274b550abc22765b52e3a4a9764fea8be053"
    assert sha(r2raw)=="ea6895197d14c6eb56cef644b2a13a345b401c02cce3267446efb1e2995af91c"
    assert sha(contractraw)=="9556b73ed0f577d64017e182a3611272ce4fd46839fcd5784dbb9cbc1f3b6a55"
    r1=json.loads(r1raw);r2=json.loads(r2raw);contract=json.loads(contractraw)
    assert len(r1["protected_axioms"])==12 and all(audit.get(k)==v for k,v in r1["protected_axioms"].items())
    assert r2["mcp_observed"] is False and r2["candidate_sha256"]==repair["source_sha256"]
    assert contract["exact_local_contract_preserved"] and contract["negative_tests"]==4 and contract["candidate_sha256"]==sha(src)
    prev=json.loads(s.read("ayv-parent-replay.json"))
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="44d359c56cbc8fa6b1a80b4071c2c28f04fddd7a"
    assert prev["axiom_count"]==22 and len(prev["parent_axioms"])==22 and prev["verified_files"]==8
    assert prev["full_index_verified"]==26 and prev["compact_files_verified"]==21
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"ayw-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYX_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
