#!/usr/bin/env python3
"""Rebind actual BAF Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["BAF_CACHE_RECEIPT"])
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
    assert len(nested)==0
    for n in nested:
        with zipfile.ZipFile(io.BytesIO(full.read(n))) as nz: assert nz.testzip() is None
    return {"full_index_verified":total,"compact_files_verified":kept,"nested_crc":len(nested)}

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


import subprocess, sys, tempfile, shutil
full=parent["full_original"]
with archive("BAF-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as f, \
     archive("BAF-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"],retain=False) as s, \
     archive("BAF-independent.zip",ci["independent_artifact"],823240,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"],retain=False) as d, \
     archive("BAF-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"],retain=False) as p, \
     archive("BAF-independent-log.zip",16614830608,217538,"3fa235adc068c7ce4c869c8b51e1f2bf15ee1b52635af35552806ee748097abc",ci["independent_run"],ci["formal_head"],retain=False) as log:
    checked=exact_index(f,s,53,53)
    assert sha(s.read("full-evidence-index.json"))=="ea126f1c54bb6a4247b5ded39b3547d01897d660d647037ec607de435124b183"
    pub=j(p,"published-receipt.json"); verified=j(p,"verified-receipt.json"); independent=j(d,"receipt.json")
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]=="0bc949d704ce05ccea2e9bd3070023e1dc444c23f0533a626c82e96490cb725e"
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]=="0a44b90a9e720b8e8f14698c06b6441f196d9c8e5225ead3f711c582c36b77b4"
    assert sha(d.read("receipt.json"))==parent["independent_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items()) and all(pub[k]==v for k,v in independent.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7740 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    assert pub["run_id"]==ci["independent_run"] and pub["independent_job_id"]==ci["independent_job"] and pub["artifact_id"]==ci["independent_artifact"] and pub["artifact_digest"]==ci["independent_digest"]
    assert len(independent["files"])==8 and set(d.namelist())=={"receipt.json"}|{"delta/"+x["path"] for x in independent["files"]}
    for x in independent["files"]:
        data=d.read("delta/"+x["path"])
        assert len(data)==x["size"] and sha(data)==x["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    audit=independent["audit"]
    assert len(audit)==10 and all(set(x)==standard for x in audit.values())
    assert s.read("fixed-head.txt").decode().strip()==parent["head"]
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    prefix="BAF/BAFR3A0/"
    assert src==s.read("GREEN/BAF.lean")==s.read(prefix+"Candidate.lean")
    assert blob(src)==parent["source_blob"] and sha(src)==parent["source_sha256"]
    assert sha(s.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    assert sha(s.read(prefix+"receipt.json"))==parent["candidate_receipt_sha256"]
    green=j(s,"GREEN/receipt.json")
    assert green["status"]=="DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY" and green["gate_order"]==["real_lean_mcp","direct_lean","output"]
    assert green["mcp_gate"]==green["direct_gate"]=="SUCCESS"
    assert green["direct_audit"]["axioms"]==audit==green["mcp_audit"]["axioms"] and not green["direct_audit"]["sorryAx"]
    assert green["direct_audit"]["error_count"]==green["direct_audit"]["warning_count"]==0
    assert green["sha256"]==sha(src) and green["blob"]==blob(src) and green["source_head"]==parent["head"]
    for name in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=j(s,prefix+name)
        assert cov["terminal"] and cov["complete"] and cov["source_sha256"]==sha(src) and cov["observed_scope"]==[1,279] and not cov["all_diagnostics"]
        assert coverage_axioms(cov)==audit
    obs=raw_observation(s,prefix+"mcp-observation-1.json")
    assert obs["success"] is True and obs["partial"] is False and raw_axioms(obs)==audit
    def log_axioms(t):
        return {m[1]:sorted(y.strip() for y in m[2].split(",")) for m in re.finditer(r"'(MGAP4D\.MathlibAnalytic\.p4Q2PZ37BAF_\w+)' depends on axioms: \[(.*?)\]",t,re.S)}
    assert log_axioms(log.read("lean-fast.log").decode())==log_axioms(s.read(prefix+"direct.log").decode())==audit
    oldpack=s.read("fixed-pack.json")
    assert sha(oldpack)==parent["historical_pack_sha256"]
    oldcfg=json.loads(oldpack)
    oldentry=oldcfg["groups"][0]["candidates"][0]
    assert oldentry["blob"]==blob(src) and oldcfg["baseline_commit"]==independent["base"]
    hist=Path("_baf_history/diagnostics/pz37baf/codeai-r3-yoshida-box-entropy-tensorization-v1").resolve()
    assert subprocess.check_output(["git","-C",str(hist),"rev-parse","HEAD"],text=True).strip()==parent["head"]
    script=hist/"audit_parent.py"
    failure=hist/"audit_r1_failure.py"
    failure2=hist/"audit_r2_failure.py"
    assert blob(failure2.read_bytes())==parent["historical_r2_failure_audit_blob"]
    assert blob(script.read_bytes())==parent["historical_audit_blob"]
    assert blob(failure.read_bytes())==parent["historical_failure_audit_blob"]
    runtime=j(s,"baseline-cache-receipt.json")["runtime"]
    assert len(parent["historical_receipts"])==34
    for n,h in parent["historical_receipts"].items(): assert sha(s.read(n))==h
    historical_dir=Path("diagnostics/pz37baf/codeai-r3-yoshida-box-entropy-tensorization-v1")
    assert not historical_dir.exists()
    historical_dir.parent.mkdir(parents=True,exist_ok=True)
    shutil.copytree(hist,historical_dir)
    with tempfile.TemporaryDirectory(prefix="baf-history-",dir=os.environ["RUNNER_TEMP"]) as td:
        temp=Path(td); oldpackpath=temp/"fixed-pack.json"; oldpackpath.write_bytes(oldpack)
        env={**os.environ,"PACK":str(oldpackpath),"RUNNER_TEMP":td,"BAE_CACHE_RECEIPT":json.dumps(runtime)}
        subprocess.run([sys.executable,str(script)],env=env,check=True,timeout=1800)
        subprocess.run([sys.executable,str(failure)],env=env,check=True,timeout=600)
        subprocess.run([sys.executable,str(failure2)],env=env,check=True,timeout=600)
        history=temp/"warm-evidence"
        for n,h in parent["historical_receipts"].items():
            actual=(history/n).read_bytes()
            assert sha(actual)==h and actual==s.read(n),n
            (out/n).write_bytes(actual)

receipt={**checked,"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"historical_pack_sha256":parent["historical_pack_sha256"],"historical_audit_blob":parent["historical_audit_blob"],"historical_receipts":parent["historical_receipts"],"historical_actual_archives_rechecked":True,"full_original_repeated_in_output":False}
(out/"baf-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("BAF_PARENT_AND_EXACT_HISTORICAL_AUDIT_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
