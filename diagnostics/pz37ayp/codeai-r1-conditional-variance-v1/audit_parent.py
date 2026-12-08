#!/usr/bin/env python3
"""Rebind actual AYO Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYO_CACHE_RECEIPT"])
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

with archive("AYO-sandbox.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYO-independent.zip",ci["independent_artifact"],472421,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYO-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYO-independent-log.zip",16224412359,207828,"98db5a64309204d18657a6b765b39055dd1aa24ef0921c59fcbcd1bb5ff5a4dd",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7607 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="6d556385bb51a49573c43b4d753f6c76ad8f905d1d7b5b5e04e9f722f001dcf6"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AYO.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AYO/AYOR3A0/"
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
    assert len(audit)==7 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,199] and cov["accounted_declarations"]==7 and not cov["all_diagnostics"]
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
    historical=(
        ("AYM-publication-original.zip",2997,"87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51"),
        ("AYN-independent-log.zip",207742,"bdfd6108550afca60d0b71ae42c7b70cb0b4404f354ffc1c6268cdffd28e04f3"),
        ("AYN-independent.zip",449743,"0533c0eea5f7bdc4a869f31d36c9a497802bb965bbdbb48f564ec68b6b65706d"),
        ("AYN-publication.zip",3136,"c4e6c49878b487965c959d84eff790e56944ffc58903a0604582671918d5257e"),
        ("AYN-sandbox.zip",50056284,"747fa010d6dd070b25e97a166b2095c216bdbefc5b440dcc87d00ada47b52a42"),
        ("AYO-R1-original.zip",50729302,"ea992ba6fab5e22a762ff75a797a0eaaeb68263e92e00723ec24bc42d0b8f98c"),
        ("AYO-R2-original.zip",101499388,"6f901ea8858e87c89fc3f7d6750a453a81b1dbdecdcbd0f6ea8c062f394f8489"))
    for filename,size,digest in historical:
        data=s.read(filename)
        assert re.fullmatch(r"[0-9a-f]{64}",digest) and len(data)==size and sha(data)==digest,filename
        with zipfile.ZipFile(io.BytesIO(data)) as z: assert z.testzip() is None
    with zipfile.ZipFile(io.BytesIO(s.read("AYO-R2-original.zip"))) as failed:
        assert failed.read("fixed-head.txt").decode().strip()=="21526cd9cb39daa4149f78199ee5224acdeef3fd"
        for n in failed.namelist():
            if n.endswith(".zip"): assert failed.read(n)==s.read(n),n
        old=failed.read("AYO/AYOR1A0/Candidate.lean")
        assert blob(old)=="16ccb3efa8ff5af990cc4827b3af875d003a3859"
        cov=json.loads(failed.read("AYO/AYOR1A0/full-source-evaluation.json"))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,196] and cov["accounted_declarations"]==7
        assert sorted((x["line"],x["severity"]) for x in cov["all_diagnostics"])==[(79,"error"),(81,"error"),(116,"error")]
        protected=json.loads(failed.read("observed-axiom-preservation.json"))["axioms"]
        assert len(protected)==1 and all(audit[k]==v for k,v in protected.items())
        repair=json.loads(s.read("ayo-r2-repair-replay.json"))
        assert len(repair["edits"])==3
        revised=old.decode()
        for before,after in repair["edits"]:
            assert revised.count(before)==1 and after==before+(" "* (len(before)-len(before.lstrip())))+"rfl\n"
            revised=revised.replace(before,after,1)
        assert revised.encode()==src
        targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYO_[\s\S]*?(?=\s*:=)",t)
        assert len(targets(old.decode()))==7 and targets(old.decode())==targets(revised)
    with zipfile.ZipFile(io.BytesIO(s.read("AYO-R1-original.zip"))) as failed1, zipfile.ZipFile(io.BytesIO(s.read("AYN-sandbox.zip"))) as ayn:
        assert failed1.read("AYN-sandbox.zip")==s.read("AYN-sandbox.zip")
        assert ayn.read("AYM-publication.zip")==s.read("AYM-publication-original.zip")
        assert sha(ayn.read("AYM-publication.zip"))=="87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51"
receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"historical_archives":len(historical),"repair_replayed":3}
(out/"ayo-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYP_PARENT_ACTUAL_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
