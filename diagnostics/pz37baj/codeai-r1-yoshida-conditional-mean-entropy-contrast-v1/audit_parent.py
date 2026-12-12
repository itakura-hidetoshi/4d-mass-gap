#!/usr/bin/env python3
"""Rebind actual BAH Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["BAI_CACHE_RECEIPT"])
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

import shutil, subprocess, sys, tempfile
standard={"Classical.choice","Quot.sound","propext"}
def j(z,n): return json.loads(z.read(n))
success(parent["run"],parent["job"],parent["head"])
success(ci["independent_run"],ci["independent_job"],ci["formal_head"])
success(ci["run_id"],ci["job_id"],ci["head_sha"])
def getarc(pin,run,head):
    return archive("unused.zip",pin["artifact"],pin["bytes"],pin["digest"],run,head,retain=False)
with getarc(parent["full_original"],parent["run"],parent["head"]) as full, getarc(parent,parent["run"],parent["head"]) as compact:
    assert sha(compact.read("full-evidence-index.json"))==parent["index_sha256"]
    rows=j(compact,"full-evidence-index.json")
    assert len(rows)==59 and len({x["path"] for x in rows})==59
    assert set(full.namelist())=={x["path"] for x in rows}
    assert set(compact.namelist())==set(full.namelist())|{"full-evidence-index.json"}
    for row in rows:
        raw=full.read(row["path"])
        assert row["included"] and len(raw)==row["bytes"] and sha(raw)==row["sha256"] and compact.read(row["path"])==raw
    assert full.read("fixed-head.txt").decode().strip()==parent["head"]
    oldpack=full.read("fixed-pack.json")
    assert blob(oldpack)==parent["historical_pack_blob"]
    source=full.read("GREEN/BAI.lean")
    assert source==full.read("BAI/BAIR2A0/Candidate.lean")
    assert blob(source)==parent["source_blob"] and sha(source)==parent["source_sha256"]
    assert source==Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    assert sha(full.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    assert sha(full.read("BAI/BAIR2A0/receipt.json"))==parent["candidate_receipt_sha256"]
    green=j(full,"GREEN/receipt.json")
    assert green["gate_order"]==["real_lean_mcp","direct_lean","output"] and green["mcp_gate"]==green["direct_gate"]=="SUCCESS"
    assert green["source_head"]==parent["head"] and green["sha256"]==sha(source)
    assert not green["independent_ci_success"] and not green["source_promoted"]
    ax={}
    for gate in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=j(full,"BAI/BAIR2A0/"+gate)
        assert cov["complete"] and cov["terminal"] and cov["source_sha256"]==sha(source) and cov["accounted_declarations"]==10 and not cov["all_diagnostics"]
        obs={row["name"]:row["axioms"] for row in cov["rows"]}
        assert len(obs)==10 and all(set(v)==standard for v in obs.values())
        if ax: assert obs==ax
        ax=obs
    obs0=j(full,"BAI/BAIR2A0/mcp-observation-1.json")["result"]
    obs=obs0["structuredContent"]["result"]
    assert json.loads(obs0["content"][0]["text"])==obs
    assert obs["success"] is True and not obs["partial"]
    rawax={}
    for item in obs["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",item["message"],re.S)
        if m:
            assert m[1] not in rawax
            rawax[m[1]]=sorted(y.strip() for y in m[2].split(","))
    assert rawax==ax
    with archive("independent.zip",ci["independent_artifact"],605733,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"],retain=False) as d:
        assert sha(d.read("receipt.json"))==parent["independent_receipt_sha256"]
        independent=j(d,"receipt.json")
        assert independent["audit"]==ax and independent["head"]==ci["formal_head"] and independent["test_merge"]==ci["test_merge"]
        assert independent["binding"]["tree"]==cfg["baseline_tree"] and independent["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
        assert len(independent["files"])==8 and set(d.namelist())=={"receipt.json"}|{"delta/"+x["path"] for x in independent["files"]}
        for x in independent["files"]:
            raw=d.read("delta/"+x["path"])
            assert len(raw)==x["size"] and sha(raw)==x["sha256"]
        o=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
        assert len(o)==ci["expected_olean_bytes"] and sha(o)==ci["expected_olean_sha256"]
    with getarc(parent["independent_log"],ci["independent_run"],ci["formal_head"]) as log:
        assert len(log.namelist())==1
    with getarc(parent["publication"],ci["run_id"],ci["head_sha"]) as pub:
        assert set(pub.namelist())=={"verified-receipt.json","published-receipt.json"}
        assert sha(pub.read("verified-receipt.json"))==parent["publication"]["verified_sha256"]
        assert sha(pub.read("published-receipt.json"))==parent["publication"]["published_sha256"]
        verified=j(pub,"verified-receipt.json"); published=j(pub,"published-receipt.json")
        assert all(published[k]==v for k,v in verified.items())
        assert published["cache_validation"]=="exact_no_build_imports_success" and published["merged_commit"]==pack["baseline_commit"]
        assert published["audit"]==ax and published["files"]==independent["files"]
        assert published["artifact_digest"]==ci["independent_digest"] and published["artifact_id"]==ci["independent_artifact"]
        assert published["binding"]==independent["binding"]
    commit=read("/git/commits/"+pack["baseline_commit"])
    assert commit["tree"]["sha"]==cfg["baseline_tree"]
    assert [x["sha"] for x in commit["parents"]]==["b5b32a57f9a5de22008b80c410b805b3019fcd64",ci["formal_head"]]
    test=read("/git/commits/"+ci["test_merge"])
    assert test["tree"]["sha"]==cfg["baseline_tree"]
    hist=Path("_bai_history/diagnostics/pz37bai/codeai-r2-yoshida-conditional-refresh-entropy-transport-v1").resolve()
    historical_dir=Path("diagnostics/pz37bai/codeai-r2-yoshida-conditional-refresh-entropy-transport-v1")
    assert not historical_dir.exists()
    assert (hist/"pack-r2.json").read_bytes()==oldpack
    assert blob((hist/"audit_parent.py").read_bytes())==parent["historical_audit_blob"]
    assert blob((hist/"audit_r1_failure.py").read_bytes())==parent["historical_failure_audit_blob"]
    historical_dir.parent.mkdir(parents=True,exist_ok=True)
    shutil.copytree(hist,historical_dir)
    oldrt=j(full,"baseline-cache-receipt.json")["runtime"]
    assert len(parent["historical_receipts"])==40
    with tempfile.TemporaryDirectory(prefix="bai-history-",dir=os.environ["RUNNER_TEMP"]) as td:
        temp=Path(td); oldpackpath=temp/"fixed-pack.json"; oldpackpath.write_bytes(oldpack)
        env={**os.environ,"PACK":str(oldpackpath),"RUNNER_TEMP":td,"BAH_CACHE_RECEIPT":json.dumps(oldrt)}
        for script in ("audit_parent.py","audit_r1_failure.py"):
            subprocess.run([sys.executable,str(historical_dir/script)],env=env,check=True,timeout=2200)
        hist_out=temp/"warm-evidence"
        for n,h in parent["historical_receipts"].items():
            actual=(hist_out/n).read_bytes()
            assert sha(actual)==h and actual==full.read(n),n
            (out/n).write_bytes(actual)
    receipt={"canonical":pack["baseline_commit"],"source_blob":blob(source),"source_sha256":sha(source),"sandbox_digest":parent["digest"],"independent_digest":ci["independent_digest"],"axiom_count":len(ax),"parent_axioms":ax,"verified_files":len(independent["files"]),"full_index_verified":len(rows),"compact_files_verified":len(rows),"historical_actual_archives_rechecked":True,"historical_receipts":parent["historical_receipts"],"full_original_repeated_in_output":False}
    (out/"bai-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAI_PARENT_AND_EXACT_HISTORICAL_AUDIT_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
