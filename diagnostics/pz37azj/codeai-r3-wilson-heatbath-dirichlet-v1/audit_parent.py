#!/usr/bin/env python3
"""Rebind actual AZI Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZI_CACHE_RECEIPT"])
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

with archive("AZI-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AZI-independent.zip",ci["independent_artifact"],459734,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AZI-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AZI-independent-log.zip",16407847003,212438,"da20505be2091b859bf91386f35681aeb1c0e1caa8851dd1d1d9da89516b42a7",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7672 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="6afd20f81c828e14550f288d9c638fd86bfe88e92f4c03115b7a1e47dd9974dd"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AZI.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AZI/AZIR2A0/"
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
    assert len(audit)==9 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,182] and cov["accounted_declarations"]==9 and not cov["all_diagnostics"]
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
    with archive("AZI-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="d5dd1758fb9627e294e001472445955642e789c0"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AZI":sha(src)} and len(summary["records"])==1
    assert summary["records"][0]["sha256"]==sha(src) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert len(trans)==1 and trans[0]["candidate"]=="AZIR2A0" and trans[0]["source_sha256"]==sha(src)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prevraw=s.read("azh-parent-replay.json")
    assert sha(prevraw)=="58e34aad33d3ea3471af09c9fb2681e4cb921b7f26bcd1a1c3db1bbe8a3a7f94"
    prev=json.loads(prevraw)
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="9a97828aaf65618710ee4f032fb24162d34f960c"
    assert prev["axiom_count"]==12 and len(prev["parent_axioms"])==12 and prev["verified_files"]==8
    assert prev["full_index_verified"]==24 and prev["compact_files_verified"]==20
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]
    repaired=s.read("azi-r1-repair-replay.json")
    assert sha(repaired)=="3cb7a83643d2859ada0ac102a9c64b013099789ba05be5cb141039673455d43b"
    rr=json.loads(repaired)
    assert rr["terminal"] and rr["target_contract_preserved"] and rr["full_original_downloaded_in_this_run"]
    assert rr["run"]==48544931285 and rr["job"]==149146547669
    assert rr["revised_blob"]==blob(src) and rr["revised_sha256"]==sha(src)
    assert len(rr["protected_axioms"])==4 and all(audit[k]==v for k,v in rr["protected_axioms"].items())
    assert sha(s.read(pref+"receipt.json"))=="295899d38e055012869625ec694d7ff631224592be91961d7c6e03004c9b5200"
    assert sum(1 for f in index if not f["included"] and f["path"].endswith(".zip"))==5

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"azi-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZJ_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)


# R2 terminal semantic obstruction: replay original bytes and actual MCP evidence.
r2=cfg["prior_semantic_failure"]
run2=read("/actions/runs/"+str(r2["run"]))
job2=read("/actions/jobs/"+str(r2["job"]))
assert run2["head_sha"]==r2["head"] and run2["status"]=="completed" and run2["conclusion"]=="failure"
assert job2["run_id"]==r2["run"] and job2["status"]=="completed" and job2["conclusion"]=="failure"
with archive("AZJ-r2-compact.zip",r2["compact"]["artifact"],r2["compact"]["bytes"],r2["compact"]["digest"],r2["run"],r2["head"]) as rc, archive("AZJ-r2-full.zip",r2["full"]["artifact"],r2["full"]["bytes"],r2["full"]["digest"],r2["run"],r2["head"],retain=False) as rf:
    idx2=json.loads(rc.read("full-evidence-index.json"))
    assert len(idx2)==23 and len({x["path"] for x in idx2})==23
    assert set(rf.namelist())=={x["path"] for x in idx2}
    assert set(rc.namelist())=={"full-evidence-index.json"}|{x["path"] for x in idx2 if x["included"]}
    assert sum(x["included"] for x in idx2)==19
    nested=0
    for x in idx2:
        data=rf.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert rc.read(x["path"])==data
        elif x["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as zz: assert zz.testzip() is None
            nested+=1
    assert nested==4 and rf.read("fixed-head.txt").decode().strip()==r2["head"]
    sraw=rf.read("summary.json")
    assert sha(sraw)=="2ada4ce009d68983b092c5187a550f6e98f699d78d887b5b3a4537d8c8f60f99"
    ss=json.loads(sraw)
    assert ss["head"]==r2["head"] and ss["baseline_commit"]==pack["baseline_commit"]
    assert ss["mcp_calls"]==3 and ss["mcp_client_starts"]==1 and not ss["winners"] and len(ss["records"])==1
    assert ss["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted"
    pref2="AZJ/AZJR2A0/"
    oldsrc=rf.read(pref2+"Candidate.lean")
    assert blob(oldsrc)==r2["source_blob"] and sha(oldsrc)==r2["source_sha256"]
    assert len(oldsrc.splitlines())==232
    rawcov=rf.read(pref2+"full-source-evaluation.json")
    assert sha(rawcov)=="17de863e7f7aa5b594b73089cd2d2126e9e979bbdba1882d912dec46d2033626"
    cov=json.loads(rawcov)
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,232] and cov["accounted_declarations"]==16 and cov["source_sha256"]==sha(oldsrc)
    assert len(cov["all_diagnostics"])==1
    diag=cov["all_diagnostics"][0]
    assert diag["line"]==124 and diag["severity"]=="error" and "Did not find an occurrence" in diag["message"]
    praw=rf.read("observed-axiom-preservation.json")
    assert sha(praw)=="067a9baa422f7cb2a1a914408f83a90c077374b012ea9a56f270ce960b920fd9"
    protected=json.loads(praw)["axioms"]
    assert len(protected)==r2["protected_count"]==13 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    rows={x["name"]:x for x in cov["rows"]}
    assert all(rows[k]["axioms"]==v and not rows[k]["diagnostics"] for k,v in protected.items())
    bad={k for k,v in rows.items() if k not in protected}
    assert bad=={"MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_"+x for x in ["blockVariance_centered","blockVariance_nonneg","dirichlet_nonneg"]}
    recraw=rf.read(pref2+"receipt.json")
    assert sha(recraw)=="45fbf040be9d89fd06e6214c4da892ec49c7aa4734879d96bac600b23565b74e"
    rec=json.loads(recraw)
    assert rec["sha256"]==sha(oldsrc) and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    payloadraw=json.loads(rf.read(pref2+"mcp-observation-1.json"))["result"]
    payload=json.loads(payloadraw["content"][0]["text"])
    assert payload==payloadraw["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
    goalraw=rf.read("internal-repair/AZJR2A0/line-124/goal.json")
    assert sha(goalraw)=="eb127f00a2e3964e9a2c314177cb18d17a2ee3db8a6e6305bdf0c10233c6affc"
    goal=json.loads(goalraw)["result"]
    assert json.loads(goal["content"][0]["text"])==goal["structuredContent"]
    assert "hlin : Integrable" in goal["structuredContent"]["goals_before"][0] and "∂mu" in goal["structuredContent"]["goals_before"][0]
    trialraw=rf.read("internal-repair/AZJR2A0/line-124/trials.json")
    assert sha(trialraw)=="c108550441f13962cdb4cbdfd3eefd534328829851209af7bd133732a3383efc"
    trials=json.loads(trialraw)["result"]
    assert json.loads(trials["content"][0]["text"])==trials["structuredContent"]
    items=trials["structuredContent"]["items"]
    assert len(items)==8 and all(x["goals"] or any(d["severity"] in ("error","warning") for d in x["diagnostics"]) for x in items)
    assert sha(rf.read("azi-parent-replay.json"))=="f98b998fabcc0926151413565f7b2f5e21a6f4aff12720b6fdf8246d332b7322"
    old_span="      rw [integral_add (hsq.sub hlin) hc,integral_sub hsq hlin,integral_const_mul,hm]\n      simp\n"
    new_span="      have hadd : (∫ V, (f V)^2 - (2*m)*f V + m^2 ∂mu) =\n          (∫ V, (f V)^2 - (2*m)*f V ∂mu) + (∫ _ : Cfg, m^2 ∂mu) :=\n        integral_add (hsq.sub hlin) hc\n      have hsub : (∫ V, (f V)^2 - (2*m)*f V ∂mu) =\n          (∫ V, (f V)^2 ∂mu) - (∫ V, (2*m)*f V ∂mu) :=\n        integral_sub hsq hlin\n      have hconst : (∫ _ : Cfg, m^2 ∂mu) = m^2 := by simp [mu]\n      rw [hadd,hsub,integral_const_mul,hm,hconst]\n"
    assert oldsrc.decode().count(old_span)==1
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert oldsrc.decode().replace(old_span,new_span).encode()==revised
    assert blob(revised)==pack["groups"][0]["candidates"][0]["blob"]
    def headers(b):
        t=b.decode()
        blocks=re.split(r"(?m)(?=^(?:def|theorem) p4Q2PZ37AZJ_)",t)[1:]
        return [re.split(r"\s*:=",x,maxsplit=1)[0] for x in blocks]
    assert headers(oldsrc)==headers(revised)
    assert re.findall(rb"(?m)^#print axioms .+$",oldsrc)==re.findall(rb"(?m)^#print axioms .+$",revised)
    proof={"head":r2["head"],"run":r2["run"],"job":r2["job"],"terminal":True,"full_index_verified":23,"compact_files_verified":19,"nested_crc":4,"full_original_downloaded_in_this_run":True,"target_contract_preserved":True,"protected_axioms":protected,"old_blob":blob(oldsrc),"revised_blob":blob(revised),"revised_sha256":sha(revised),"observed_obstruction":"integral_add rewrite could not match pointwise lambda expression","typed_repair":"explicit integral_add and integral_sub equality targets; preserve all declarations"}
    (out/"azj-r2-repair-replay.json").write_text(json.dumps(proof,sort_keys=True,indent=2)+"\n")
    print("AZJ_R2_REPAIR_REPLAY_SUCCESS",json.dumps(proof,sort_keys=True),flush=True)
