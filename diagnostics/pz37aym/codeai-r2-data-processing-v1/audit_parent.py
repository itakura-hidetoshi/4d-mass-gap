#!/usr/bin/env python3
"""Rebind actual AYL Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYL_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert rt["artifact_id"]==ci["publication_artifact"] and rt["artifact_bytes"]==ci["publication_bytes"] and rt["artifact_digest"]==ci["publication_digest"]
assert rt["published_receipt_sha256"]==ci["published_receipt_sha256"] and rt["verified_receipt_sha256"]==ci["verified_receipt_sha256"]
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
def archive(label,aid,size,digest,run,head):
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
    (out/label).write_bytes(raw)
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
with archive("AYL-sandbox.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYL-independent.zip",ci["independent_artifact"],559677,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYL-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYL-independent-log.zip",16177181352,207243,"4a55cea65b6e93f63f8907fb1fd1053503019dd5b0817792bcc4f6859c1f5137",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    v=json.loads(p.read("verified-receipt.json"))
    assert all(pub[k]==val for k,val in v.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7598 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="3722616f08a63d92f9015feffad8a84269541009b360990c937a02c235b60799"
    assert all(pub[k]==val for k,val in independent.items())
    assert len(independent["files"])==8
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    green=s.read("GREEN/AYL.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    assert src==green==s.read("AYL/AYLR2A0/Candidate.lean")
    assert sha(src)==parent["source_sha256"] and blob(src)==parent["source_blob"]
    assert sha(s.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    rec=json.loads(s.read("GREEN/receipt.json"))
    assert s.read("fixed-head.txt").decode().strip()==parent["head"]
    assert rec["source_head"]==parent["head"] and rec["sha256"]==sha(src)
    assert rec["gate_order"]==["real_lean_mcp","direct_lean","output"]
    assert rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS" and rec["exit_code"]==0
    assert rec["mcp_called"] and rec["direct_called"]
    audit=independent["audit"]
    assert len(audit)==12 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full_source_evaluation","direct_full_source_evaluation"):
        cov=rec[key]
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,334] and not cov["all_diagnostics"]
        assert {r["name"]:r["axioms"] for r in cov["rows"]}==audit
    raw=json.loads(s.read("AYL/AYLR2A0/mcp-observation-1.json"))["result"]
    paymoad=json.loads(raw["content"][0]["text"])
    assert paymoad==raw["structuredContent"]["result"] and not paymoad["partial"] and not paymoad["timed_out"]
    pattern=r"'([^']+)' depends on axioms: \[([^\]]*)\]"
    def collect(matches):
        result={}
        for name,axioms in matches:
            if name not in audit: continue
            vals=sorted(x.strip() for x in axioms.split(",") if x.strip())
            if name in result: assert result[name]==vals
            result[name]=vals
        return result
    assert collect(m for item in paymoad["items"] for m in re.findall(pattern,item["message"]))==audit
    assert collect(re.findall(pattern,s.read("AYL/AYLR2A0/direct.log").decode()))==audit
    assert collect(re.findall(pattern,log.read("lean-fast.log").decode()))==audit
    for filename,digest,size in (
        ("AYK-independent-log.zip","d8405248907f572f95a062f346e1084c7c3259aa3506ed46b1b21e60d445c237",207301),
        ("AYK-independent.zip","8268d5ce33509dcbe93dff299b00b580b2362a0cdff2a3d3ff75a7bbb5512b7e",496997),
        ("AYK-publication.zip","bf547db07bb49f0d95d646936da014d21807cab4dc3e2b74d86d9bb3467dce5f",3138),
        ("AYK-sandbox.zip","b7429f980dd4cabc7e197686fc32f68c6da0955c82bc80a74be2da17b7f690ed",10996479),
        ("AYL-R1-original.zip","4b00e2c6b0e329bd77be93d40f2bfece3c42d31fe964fdceeb670376f4ffe45d",11726395)):
        data=s.read(filename)
        assert len(data)==size and sha(data)==digest,filename
        with zipfile.ZipFile(io.BytesIO(data)) as z: assert z.testzip() is None
    prior=json.loads(s.read("ayl-r1-repair-replay.json"))
    assert prior["targets_preserved"]==12 and len(prior["protected"])==6
    assert all(audit[k]==v for k,v in prior["protected"].items())
    with zipfile.ZipFile(io.BytesIO(s.read("AYL-R1-original.zip"))) as z:
        old=z.read("AYL/AYLR1A0/Candidate.lean").decode()
    assert old.count(prior["edit"]["old"])==1 and old.replace(prior["edit"]["old"],prior["edit"]["new"],1).encode()==green
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert len(d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean"))==ci["expected_olean_bytes"]

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"historical_archives":5}
(out/"ayl-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYM_PARENT_ACTUAL_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
