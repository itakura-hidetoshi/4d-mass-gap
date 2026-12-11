#!/usr/bin/env python3
"""Rebind actual AZN Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZN_CACHE_RECEIPT"])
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

with archive("AZN-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AZN-independent.zip",ci["independent_artifact"],498518,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AZN-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AZN-independent-log.zip",16467569284,213275,"42ca99e24922ee0551b541de400a89b70533305ddd729a89b097150203443fd1",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7687 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="28c8bb3698815a1e3e9827b116965f99508feb2fd1bb27abbe495255276089ba"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AZN.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AZN/AZNR2A0/"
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
    assert len(audit)==17 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,296] and cov["accounted_declarations"]==17 and not cov["all_diagnostics"]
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
    with archive("AZN-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="0d1dd44354e9512dd3b4f5e090b642c4b7364371"
    assert summary["mcp_calls"]>=1 and summary["mcp_client_starts"]>=1
    assert summary["winners"]=={"AZN":sha(src)} and len(summary["records"])>=1
    assert any(x["sha256"]==sha(src) for x in summary["records"]) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert any(x["candidate"]=="AZNR2A0" and x["source_sha256"]==sha(src) for x in trans)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prevraw=s.read("azm-parent-replay.json")
    assert sha(prevraw)=="7ad1ef22068c020f205bf792c2a63db623babd7663f52c5025808360d5f40cd4"
    prev=json.loads(prevraw)
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="b6d08dbdeb53f6a45ccfaf08bb3c5bdeb9e381ad"
    assert prev["axiom_count"]==15 and len(prev["parent_axioms"])==15 and prev["verified_files"]==8
    assert prev["full_index_verified"]==24 and prev["compact_files_verified"]==20
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]
    assert sha(s.read(pref+"receipt.json"))=="b18e316e379dfda6c6fc9a1378196318c3340a7107f1ad17ffbe1fa85806b906"
    assert sum(1 for f in index if not f["included"] and f["path"].endswith(".zip"))==5

    # AZN's own failed R1 is historical parent evidence, not an AZO failure.
    prior=cfg["parent_prior_semantic_failure"]
    replay_raw=s.read("azn-r1-repair-replay.json")
    assert sha(replay_raw)==prior["replay_sha256"]
    replay=json.loads(replay_raw)
    assert all(replay[k]==prior[k] for k in ("head","run","job"))
    assert replay["terminal"] and replay["target_contract_preserved"]
    assert replay["old_blob"]==prior["source_blob"]
    assert replay["revised_blob"]==parent["source_blob"] and replay["revised_sha256"]==parent["source_sha256"]
    assert replay["observed_error_count"]==7 and replay["observed_warning_count"]==0 and replay["unsuccessful_trials"]==24
    assert len(replay["protected_axioms"])==6 and all(audit[k]==v for k,v in replay["protected_axioms"].items())
    (out/"azn-r1-repair-replay.json").write_bytes(replay_raw)

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False,"parent_prior_replay_sha256":prior["replay_sha256"]}
(out/"azn-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZO_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)


# Re-evaluate actual AZO R1 terminal failure before candidate evaluation.
r1=cfg["prior_semantic_failure"]
run1=read("/actions/runs/"+str(r1["run"]))
job1=read("/actions/jobs/"+str(r1["job"]))
assert run1["head_sha"]==r1["head"] and run1["status"]=="completed" and run1["conclusion"]=="failure"
assert job1["run_id"]==r1["run"] and job1["status"]=="completed" and job1["conclusion"]=="failure"
with archive("AZO-r1-compact.zip",r1["compact"]["artifact"],r1["compact"]["bytes"],r1["compact"]["digest"],r1["run"],r1["head"]) as rc, archive("AZO-r1-full.zip",r1["full"]["artifact"],r1["full"]["bytes"],r1["full"]["digest"],r1["run"],r1["head"],retain=False) as rf:
    idx=json.loads(rc.read("full-evidence-index.json"))
    assert len(idx)==24 and len({x["path"] for x in idx})==24
    assert set(rf.namelist())=={x["path"] for x in idx}
    assert set(rc.namelist())=={"full-evidence-index.json"}|{x["path"] for x in idx if x["included"]}
    assert sum(x["included"] for x in idx)==20
    nested=0
    for x in idx:
        data=rf.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert rc.read(x["path"])==data
        elif x["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as zz: assert zz.testzip() is None
            nested+=1
    assert nested==4 and rf.read("fixed-head.txt").decode().strip()==r1["head"]
    pref="AZO/AZOR1A0/"
    hashes={pref+"full-source-evaluation.json":"20543ef70fcb91c0ff517bc0f47d9b915eb350c94d810ed26e6e983c95d9d95a",pref+"mcp-observation-1.json":"1c2b0c7369f2285bbf58b57ecb6c46ba410ece615ff140ddb372dfb9b6a5a396",pref+"receipt.json":"da0866015caedd5eafbb244866d9dcdcf6675440cbf7b89d332a31416cb7dca9","azn-parent-replay.json":"ef224cfc292fad2a82311a150a3d85072fa165adcb4b7475cfc352443c52bc8f","azn-r1-repair-replay.json":"69347a68cd2b278f84e9dd2db1e1dd8d3fd25a7712ca296d65ddcbb19e9d9e11","observed-axiom-preservation.json":"71f9407ec1041b7f41e36abd55ac9b39640c7ed6a084d896d9ba45ba0925a326","internal-obstructions.json":"86e3ce00fbb540d8a2ee62447b1f2a7a8e031141346b9b4083068f3fdb94bc96","internal-repair/AZOR1A0/whole-source-repair-plan.json":"0f8ef01b70603ffc4535d41663ef366df3ff179171a2b6d638b7a0cf34f9c598","internal-repair/AZOR1A0/line-133/goal.json":"ad461f7c9d425533cb83c4d8764d7498ada37047a08d27f0dc5285654656c16a","internal-repair/AZOR1A0/line-133/trials.json":"ca59e87692b68fea78211feefd3377371864047f64643e930d555857fc954097","summary.json":"96ce748374e91f52c9c50e7a147d49652430020beda1513436573288d7d71d40"}
    for name,digest in hashes.items(): assert sha(rf.read(name))==digest,name
    ss=json.loads(rf.read("summary.json"))
    assert ss["head"]==r1["head"] and ss["baseline_commit"]==pack["baseline_commit"] and ss["baseline_tree_preserved"]
    assert ss["mcp_calls"]==3 and ss["mcp_client_starts"]==1 and not ss["winners"] and len(ss["records"])==1
    assert ss["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted"
    oldsrc=rf.read(pref+"Candidate.lean")
    assert sha(oldsrc)==r1["source_sha256"] and blob(oldsrc)==r1["source_blob"] and len(oldsrc.splitlines())==366
    assert oldsrc==Path("diagnostics/pz37azo/codeai-r2-yoshida-dyadic-poincare-v1/r1-observed.lean.txt").read_bytes()
    cov=json.loads(rf.read(pref+"full-source-evaluation.json"))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,366] and cov["accounted_declarations"]==13 and cov["source_sha256"]==sha(oldsrc)
    diag=cov["all_diagnostics"]
    assert len(diag)==2 and all(d["severity"]=="error" for d in diag) and sorted(d["line"] for d in diag)==[133,167]
    assert any(d["line"]==133 and "Tactic `rewrite` failed" in d["message"] and "fun U => v ^ 2 * g U ^ 2" in d["message"] for d in diag)
    assert any(d["line"]==167 and "unsolved goals" in d["message"] and "Pow beta S f (n + 1)" in d["message"] for d in diag)
    protected=json.loads(rf.read("observed-axiom-preservation.json"))["axioms"]
    prefix="MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_"
    assert set(protected)=={prefix+x for x in ["dyadic_transfer","power_add","moment","centered_moment_decay","dirichlet_shift","centered_dirichlet"]}
    assert len(protected)==r1["protected_count"] and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    rows={x["name"]:x for x in cov["rows"]}
    assert set(rows)==set(pack["groups"][0]["declarations"])
    assert all(rows[k]["axioms"]==v and not rows[k]["diagnostics"] for k,v in protected.items())
    rec=json.loads(rf.read(pref+"receipt.json"))
    assert rec["sha256"]==sha(oldsrc) and rec["mcp_called"] and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    mp=json.loads(rf.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(mp["content"][0]["text"])
    assert payload==mp["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
    pattern=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    raw_axioms={k:sorted(x.strip() for x in v.split(",") if x.strip()) for item in payload["items"] for k,v in re.findall(pattern,item["message"])}
    assert raw_axioms=={k:v["axioms"] for k,v in rows.items()}
    local="internal-repair/AZOR1A0/line-133/"
    goal=json.loads(rf.read(local+"goal.json"))["result"]
    assert json.loads(goal["content"][0]["text"])==goal["structuredContent"] and goal["structuredContent"]["goals_before"]
    tr=json.loads(rf.read(local+"trials.json"))["result"]
    assert json.loads(tr["content"][0]["text"])==tr["structuredContent"]
    items=tr["structuredContent"]["items"]
    assert len(items)==8 and all(x["goals"] or any(d["severity"] in ("error","warning") for d in x["diagnostics"]) for x in items)
    plan=json.loads(rf.read("internal-repair/AZOR1A0/whole-source-repair-plan.json"))
    assert plan["source_sha256"]==sha(oldsrc) and plan["scope"]==[1,366] and plan["source_contract_preserved"]
    assert plan["protected_axioms"]==protected and plan["all_diagnostics"]==diag
    assert {k for k,v in plan["classifications"].items() if v=="direct"}=={prefix+"integral_cs",prefix+"power_symmetric"}
    assert sum(v=="dependency_obstruction" for v in plan["classifications"].values())==5
    obstruction=json.loads(rf.read("internal-obstructions.json"))
    assert len(obstruction)==1 and obstruction[0]["stage"]=="requires_typed_or_multiline_structural_repair"
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    source=oldsrc.decode()
    for before,after in r1["edits"]:
        assert source.count(before)==1
        source=source.replace(before,after,1)
    assert source.encode()==revised and blob(revised)==pack["groups"][0]["candidates"][0]["blob"]
    def headers(b): return [re.split(r"\s*:=",x,maxsplit=1)[0] for x in re.split(r"(?m)(?=^(?:theorem|def) p4Q2PZ37AZO_)",b.decode())[1:]]
    assert len(headers(revised))==13 and headers(oldsrc)==headers(revised)
    assert re.findall(rb"(?m)^import .+$",oldsrc)==re.findall(rb"(?m)^import .+$",revised)
    assert re.findall(rb"(?m)^#print axioms .+$",oldsrc)==re.findall(rb"(?m)^#print axioms .+$",revised)
    proof={"head":r1["head"],"run":r1["run"],"job":r1["job"],"terminal":True,"full_index_verified":24,"compact_files_verified":20,"nested_crc":4,"full_original_downloaded_in_this_run":True,"target_contract_preserved":True,"protected_axioms":protected,"old_blob":blob(oldsrc),"revised_blob":blob(revised),"revised_sha256":sha(revised),"observed_error_count":2,"observed_warning_count":0,"unsuccessful_trials":8,"typed_repair":"explicit integral add/sub equations and congruence through exact AZN power_shift"}
    (out/"azo-r1-repair-replay.json").write_text(json.dumps(proof,sort_keys=True,indent=2)+"\n")
    print("AZO_R1_REPAIR_REPLAY_SUCCESS",json.dumps(proof,sort_keys=True),flush=True)
