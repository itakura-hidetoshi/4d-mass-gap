#!/usr/bin/env python3
"""Rebind actual AYM Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYM_CACHE_RECEIPT"])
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
with archive("AYM-sandbox.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYM-independent.zip",ci["independent_artifact"],443174,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYM-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYM-independent-log.zip",16212014890,207273,"93b187819dfa165b128956e8e561e104e6c0b58a88eb897d33e5ffac3b67a63d",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    v=json.loads(p.read("verified-receipt.json"))
    assert all(pub[k]==val for k,val in v.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7601 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="33d9ebc81507e426c60e38700bb819b9a4c75721b0d3bd69cbda8ac8fdcb6749"
    assert all(pub[k]==val for k,val in independent.items())
    assert len(independent["files"])==8
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    green=s.read("GREEN/AYM.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    assert src==green==s.read("AYM/AYMR2A0/Candidate.lean")
    assert sha(src)==parent["source_sha256"] and blob(src)==parent["source_blob"]
    assert sha(s.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    rec=json.loads(s.read("GREEN/receipt.json"))
    assert s.read("fixed-head.txt").decode().strip()==parent["head"]
    assert rec["source_head"]==parent["head"] and rec["sha256"]==sha(src)
    assert rec["gate_order"]==["real_lean_mcp","direct_lean","output"]
    assert rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS" and rec["exit_code"]==0
    assert rec["mcp_called"] and rec["direct_called"]
    audit=independent["audit"]
    assert len(audit)==11 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full_source_evaluation","direct_full_source_evaluation"):
        cov=rec[key]
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,209] and not cov["all_diagnostics"]
        assert {r["name"]:r["axioms"] for r in cov["rows"]}==audit
    raw=json.loads(s.read("AYM/AYMR2A0/mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
    pattern=r"'([^']+)' depends on axioms: \[([^\]]*)\]"
    def collect(matches):
        result={}
        for name,axioms in matches:
            if name not in audit: continue
            vals=sorted(x.strip() for x in axioms.split(",") if x.strip())
            if name in result: assert result[name]==vals
            result[name]=vals
        return result
    assert collect(m for item in payload["items"] for m in re.findall(pattern,item["message"]))==audit
    assert collect(re.findall(pattern,s.read("AYM/AYMR2A0/direct.log").decode()))==audit
    assert collect(re.findall(pattern,log.read("lean-fast.log").decode()))==audit
    for filename,digest,size in (
        ("AYL-independent-log.zip","4a55cea65b6e93f63f8907fb1fd1053503019dd5b0817792bcc4f6859c1f5137",207243),
        ("AYL-independent.zip","c96e991c31443354e757fdba4566b42dc27569bc59a116176d076987c82ae4cb",559677),
        ("AYL-publication.zip","e8c632b48a184ac395caf8363241d8aaa2418d50237e7e007fbdf8b8e7d4d0a3",3048),
        ("AYL-sandbox.zip","d37b427d0a9689b6bd5ba414a8a1fd3f5b6be5aa931055a04882da870df1fe7d",23725935),
        ("AYM-R1-original.zip","a2752baf4dfd01a49db48cc86dc3a3deb98e1f4582f9ac5c5ec9eb9d60ded994",24515680)):
        data=s.read(filename)
        assert len(data)==size and sha(data)==digest,filename
        with zipfile.ZipFile(io.BytesIO(data)) as z: assert z.testzip() is None
    prior=json.loads(s.read("aym-r1-repair-replay.json"))
    assert prior["targets_preserved"]==11 and len(prior["protected"])==9
    assert all(audit[k]==v for k,v in prior["protected"].items())
    with zipfile.ZipFile(io.BytesIO(s.read("AYM-R1-original.zip"))) as z:
        old=z.read("AYM/AYMR1A0/Candidate.lean").decode()
    patched=old
    assert len(prior["edits"])==2
    for edit in prior["edits"]:
        assert old.count(edit["old"])==1
        patched=patched.replace(edit["old"],edit["new"],1)
    assert patched.encode()==green
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert len(d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean"))==ci["expected_olean_bytes"]

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"historical_archives":5}
(out/"aym-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYN_PARENT_ACTUAL_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
