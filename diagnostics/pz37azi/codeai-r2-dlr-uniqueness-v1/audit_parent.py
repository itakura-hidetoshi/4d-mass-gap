#!/usr/bin/env python3
"""Rebind actual AZH Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZH_CACHE_RECEIPT"])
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

with archive("AZH-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AZH-independent.zip",ci["independent_artifact"],468329,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AZH-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AZH-independent-log.zip",16402604988,212189,"4eb7378fa51710919a6753bed4ded9df2e397f1257a331e3f40ffd5dc2521f2a",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7669 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="3f7766920062460bb90207c179b0924ace197a297bb92b723589a8713eba3852"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AZH.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AZH/AZHR1A0/"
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
    assert len(audit)==12 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,218] and cov["accounted_declarations"]==12 and not cov["all_diagnostics"]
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
    with archive("AZH-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="5a699509f6e5f198986431d308e122ad33e26192"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AZH":sha(src)} and len(summary["records"])==1
    assert summary["records"][0]["sha256"]==sha(src) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert len(trans)==1 and trans[0]["candidate"]=="AZHR1A0" and trans[0]["source_sha256"]==sha(src)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prevraw=s.read("azg-parent-replay.json")
    assert sha(prevraw)=="515b0c01b817831a6c6ff7d3472c6c88d0a4cf36831cca9b0ac814cf8c394acc"
    prev=json.loads(prevraw)
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="94ad35575da97e68941996ccdb03fc186e8a02e9"
    assert prev["axiom_count"]==15 and len(prev["parent_axioms"])==15 and prev["verified_files"]==8
    assert prev["full_index_verified"]==26 and prev["compact_files_verified"]==21
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]
    assert sha(s.read(pref+"receipt.json"))=="cec32a985fb3ec4807a7ed32c73896eae055852458e1b9602e40a15353c53688"
    assert sum(1 for f in index if not f["included"] and f["path"].endswith(".zip"))==4

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"azh-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZI_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)


# Re-evaluate failed R1 on its own exact source, rather than infer validity from a new candidate.
r1=cfg["prior_failed_sandbox"]
rr=read("/actions/runs/"+str(r1["run"]))
rj=read("/actions/jobs/"+str(r1["job"]))
assert rr["head_sha"]==r1["head"] and rr["status"]=="completed" and rr["conclusion"]=="failure"
assert rj["run_id"]==r1["run"] and rj["status"]=="completed" and rj["conclusion"]=="failure"
with archive("AZI-r1-compact.zip",r1["compact"]["artifact"],r1["compact"]["bytes"],r1["compact"]["digest"],r1["run"],r1["head"]) as c, archive("AZI-r1-full.zip",r1["full"]["artifact"],r1["full"]["bytes"],r1["full"]["digest"],r1["run"],r1["head"],retain=False) as f:
    idx=json.loads(c.read("full-evidence-index.json"))
    assert len(idx)==32 and len({x["path"] for x in idx})==32
    assert set(f.namelist())=={x["path"] for x in idx}
    assert set(c.namelist())=={"full-evidence-index.json"}|{x["path"] for x in idx if x["included"]}
    assert sum(x["included"] for x in idx)==28
    nested_count=0
    for x in idx:
        data=f.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert c.read(x["path"])==data
        elif x["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as z: assert z.testzip() is None
            nested_count+=1
    assert nested_count==4
    assert f.read("fixed-head.txt").decode().strip()==r1["head"]
    sraw=f.read("summary.json")
    assert sha(sraw)=="45ae6705b713f6fb2f81b007d9ff527a02af183363a22a84f1d2269804b747e7"
    summ=json.loads(sraw)
    assert summ["head"]==r1["head"] and summ["baseline_commit"]==pack["baseline_commit"] and not summ["winners"]
    assert summ["mcp_calls"]==8 and len(summ["records"])==2 and summ["internal_loop_obstruction"]
    praw=f.read("observed-axiom-preservation.json")
    assert sha(praw)=="f0fb3b74c08de6d8ed83015c804a4c1874ffca3ff21bb84b2ea39bb2a6f87110"
    protected=json.loads(praw)["axioms"]
    assert len(protected)==4 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    for cid,expected,err in [("AZIR1A0",r1["prior_seed_blob"],2),("AZIR1A1",r1["prior_repair_blob"],1)]:
        pr="AZI/"+cid+"/"
        source=f.read(pr+"Candidate.lean")
        assert blob(source)==expected
        cov=json.loads(f.read(pr+"full-source-evaluation.json"))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,182] and cov["accounted_declarations"]==9 and cov["source_sha256"]==sha(source)
        assert len(cov["all_diagnostics"])==err
        rows={x["name"]:x for x in cov["rows"]}
        assert all(rows[k]["axioms"]==v and not rows[k]["diagnostics"] for k,v in protected.items())
        raw=json.loads(f.read(pr+"mcp-observation-1.json"))["result"]
        payload=json.loads(raw["content"][0]["text"])
        assert payload==raw["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
        rec=json.loads(f.read(pr+"receipt.json"))
        assert rec["sha256"]==sha(source) and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    assert sha(f.read("AZI/AZIR1A1/receipt.json"))=="8b428b27c1dd19553d6d085bc3afbb6790da0e5cf35758e8c013f85a6fac27aa"
    assert sha(f.read("AZI/AZIR1A1/full-source-evaluation.json"))=="a47b6344dae78f862ac8caeb1a377dae07fc9a5f195fb75b54e3efda26bc1e21"
    assert cov["all_diagnostics"][0]["line"]==120 and "Prod.property" in cov["all_diagnostics"][0]["message"]
    graw=f.read("internal-repair/AZIR1A1/line-120/goal.json")
    assert sha(graw)=="17f9892d06ca951a1cd86d76d8e0aa8060c6edc5000587157a8f35bbbe12ac89"
    goal=json.loads(graw)["result"]
    assert json.loads(goal["content"][0]["text"])==goal["structuredContent"]
    assert "e : IE\n⊢ U e = V e" in goal["structuredContent"]["goals_before"][0]
    traw=f.read("internal-repair/AZIR1A0/line-154/trials.json")
    assert sha(traw)=="e5ac16a9c71f5b5daea2d961dfc9ad7f416d512b0575cdb04f810b74852c8455"
    trials=json.loads(traw)["result"]
    trialpayload=json.loads(trials["content"][0]["text"])
    assert trialpayload==trials["structuredContent"]
    trial=next(x for x in trialpayload["items"] if x["snippet"]=="exact?")
    assert not trial["timed_out"] and not trial["goals"] and any("exact frequently_imp_distrib_right.mpr hn" in d["message"] for d in trial["diagnostics"])
    assert not any(d["severity"] in ("error","warning") for d in trial["diagnostics"])
    original=f.read("AZI/AZIR1A0/Candidate.lean")
    prior=f.read("AZI/AZIR1A1/Candidate.lean")
    assert original.count(b"    simpa using hn\n")==1 and original.replace(b"    simpa using hn\n",b"    exact?\n")==prior
    old="      congr 1\n      funext e\n      exact h e e.property\n"
    new="      have heq : F.restrict U = F.restrict V := by\n        exact funext (fun e : F => h e.1 e.2)\n      exact congrArg (fun x : F → G => f x) heq\n"
    assert prior.decode().count(old)==1 and prior.count(b"    exact?\n")==1
    expected=prior.decode().replace(old,new).replace("    exact?\n","    exact frequently_imp_distrib_right.mpr hn\n").encode()
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert expected==revised and blob(revised)==pack["groups"][0]["candidates"][0]["blob"]
    assert sha(f.read("azh-parent-replay.json"))=="58e34aad33d3ea3471af09c9fb2681e4cb921b7f26bcd1a1c3db1bbe8a3a7f94"
    # Exact ordered declaration headers and audit commands remain identical.
    header=lambda b: [re.split(r"\s*:=|\n  \|",x,maxsplit=1)[0] for x in re.split(r"(?m)(?=^theorem p4Q2PZ37AZI_)",b.decode())[1:]]
    assert header(original)==header(revised)
    assert re.findall(rb"(?m)^#print axioms .+$",original)==re.findall(rb"(?m)^#print axioms .+$",revised)
    result={"run":r1["run"],"job":r1["job"],"head":r1["head"],"terminal":True,"full_index_verified":32,"compact_files_verified":28,"nested_crc":4,"full_original_downloaded_in_this_run":True,"target_contract_preserved":True,"protected_axioms":protected,"revised_blob":blob(revised),"revised_sha256":sha(revised),"remaining_r1_obstruction":"finite restriction congruence expanded to all IE rather than subtype F","typed_repair":"restrict equality at e : F then congrArg; exact term from successful R1 trial for frequently"}
    (out/"azi-r1-repair-replay.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print("AZI_R1_REPAIR_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
