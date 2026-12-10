#!/usr/bin/env python3
"""Rebind actual AZJ Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZJ_CACHE_RECEIPT"])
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

with archive("AZJ-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AZJ-independent.zip",ci["independent_artifact"],475663,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AZJ-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AZJ-independent-log.zip",16411336112,212234,"62f73a2cabd9c65264bab39d15cae4f5fe29afb988ea35bc9dc2770bfe3b777c",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7676 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="470e902cae37bd32e66a1f08c23cce97d9e3a215c160431e905b7b0159ba8dbf"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AZJ.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AZJ/AZJR3A0/"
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
    assert len(audit)==16 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,238] and cov["accounted_declarations"]==16 and not cov["all_diagnostics"]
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
    with archive("AZJ-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="c6e1312352e71ec750bef3f4227c2a058d8983c8"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AZJ":sha(src)} and len(summary["records"])==1
    assert summary["records"][0]["sha256"]==sha(src) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert len(trans)==1 and trans[0]["candidate"]=="AZJR3A0" and trans[0]["source_sha256"]==sha(src)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prevraw=s.read("azi-parent-replay.json")
    assert sha(prevraw)=="f98b998fabcc0926151413565f7b2f5e21a6f4aff12720b6fdf8246d332b7322"
    prev=json.loads(prevraw)
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="87e4e89d40052238b3aed9e95cd6f90ad8fa7092"
    assert prev["axiom_count"]==9 and len(prev["parent_axioms"])==9 and prev["verified_files"]==8
    assert prev["full_index_verified"]==26 and prev["compact_files_verified"]==21
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]
    repaired=s.read("azj-r2-repair-replay.json")
    assert sha(repaired)=="36048bc1b3f1c389993b47a679c0199f7daeddcccf869f2b7efe1b294a3975d9"
    rr=json.loads(repaired)
    assert rr["terminal"] and rr["target_contract_preserved"] and rr["full_original_downloaded_in_this_run"]
    assert rr["run"]==48553213086 and rr["job"]==149175548004
    assert rr["revised_blob"]==blob(src) and rr["revised_sha256"]==sha(src)
    assert len(rr["protected_axioms"])==13 and all(audit[k]==v for k,v in rr["protected_axioms"].items())
    assert sha(s.read(pref+"receipt.json"))=="cf0db3362ec9d68779e8b74381508d10313ad4804c184472bc9aceeea0450c6b"
    assert sum(1 for f in index if not f["included"] and f["path"].endswith(".zip"))==5

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"azj-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZK_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)


# Re-evaluate exact R1 failure; no trial is fabricated for a multiline diagnostic.
r1=cfg["prior_semantic_failure"]
run1=read("/actions/runs/"+str(r1["run"]))
job1=read("/actions/jobs/"+str(r1["job"]))
assert run1["head_sha"]==r1["head"] and run1["status"]=="completed" and run1["conclusion"]=="failure"
assert job1["run_id"]==r1["run"] and job1["status"]=="completed" and job1["conclusion"]=="failure"
with archive("AZK-r1-compact.zip",r1["compact"]["artifact"],r1["compact"]["bytes"],r1["compact"]["digest"],r1["run"],r1["head"]) as rc, archive("AZK-r1-full.zip",r1["full"]["artifact"],r1["full"]["bytes"],r1["full"]["digest"],r1["run"],r1["head"],retain=False) as rf:
    idx1=json.loads(rc.read("full-evidence-index.json"))
    assert len(idx1)==21 and len({x["path"] for x in idx1})==21
    assert set(rf.namelist())=={x["path"] for x in idx1}
    assert set(rc.namelist())=={"full-evidence-index.json"}|{x["path"] for x in idx1 if x["included"]}
    assert sum(x["included"] for x in idx1)==17
    nested=0
    for x in idx1:
        data=rf.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert rc.read(x["path"])==data
        elif x["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as zz: assert zz.testzip() is None
            nested+=1
    assert nested==4 and rf.read("fixed-head.txt").decode().strip()==r1["head"]
    sraw=rf.read("summary.json")
    assert sha(sraw)=="c4a1d4a00d845e736e0d6ae937936cecc7a7f551b2e991c2c089c2539506a52a"
    ss=json.loads(sraw)
    assert ss["head"]==r1["head"] and ss["baseline_commit"]==pack["baseline_commit"]
    assert ss["mcp_calls"]==1 and ss["mcp_client_starts"]==1 and not ss["winners"] and len(ss["records"])==1
    assert ss["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted"
    pref1="AZK/AZKR1A0/"
    oldsrc=rf.read(pref1+"Candidate.lean")
    assert blob(oldsrc)==r1["source_blob"] and sha(oldsrc)==r1["source_sha256"] and len(oldsrc.splitlines())==307
    rawcov=rf.read(pref1+"full-source-evaluation.json")
    assert sha(rawcov)=="609d73658c84c12d491a3324c8502b06c44067a0a234b57c12fa131b57d255e7"
    cov=json.loads(rawcov)
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,307] and cov["accounted_declarations"]==13 and cov["source_sha256"]==sha(oldsrc)
    assert len(cov["all_diagnostics"])==1
    diag=cov["all_diagnostics"][0]
    assert diag["line"]==181 and diag["severity"]=="error" and "unsolved goals" in diag["message"] and "Single beta S A" in diag["message"] and "∂mu = 0" in diag["message"]
    praw=rf.read("observed-axiom-preservation.json")
    assert sha(praw)=="9a5efddccce15f0f1a1649a6c906668e5c4d2b6057cacda505583f7ed452d586"
    protected=json.loads(praw)["axioms"]
    assert len(protected)==r1["protected_count"]==11 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    rows={x["name"]:x for x in cov["rows"]}
    assert all(rows[k]["axioms"]==v and not rows[k]["diagnostics"] for k,v in protected.items())
    prefix="MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_"
    assert set(rows)-set(protected)=={prefix+"finite_variance_covariance",prefix+"finite_ball_covariance"}
    recraw=rf.read(pref1+"receipt.json")
    assert sha(recraw)=="ac063d65365b566a6e34226483393b8a41045b8f6881d11bc91c2c5d7f699be4"
    rec=json.loads(recraw)
    assert rec["sha256"]==sha(oldsrc) and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    mraw=rf.read(pref1+"mcp-observation-1.json")
    assert sha(mraw)=="03a6e60b6ebfb77edac50faf34981a78fdb772990bc35d7e8af0b64b9cd5da3b"
    payloadraw=json.loads(mraw)["result"]
    payload=json.loads(payloadraw["content"][0]["text"])
    assert payload==payloadraw["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
    planraw=rf.read("internal-repair/AZKR1A0/whole-source-repair-plan.json")
    assert sha(planraw)=="2ee5c9c00668a3caaf570e640353823be93e48c5528379de99063cb91b533fef"
    plan=json.loads(planraw)
    assert plan["source_sha256"]==sha(oldsrc) and plan["scope"]==[1,307] and plan["source_contract_preserved"]
    assert plan["protected_axioms"]==protected and plan["all_diagnostics"]==cov["all_diagnostics"]
    assert plan["classifications"][prefix+"finite_variance_covariance"]=="direct"
    assert plan["classifications"][prefix+"finite_ball_covariance"]=="dependency_obstruction"
    oraw=rf.read("internal-obstructions.json")
    assert sha(oraw)=="22ae4abce75e7d5ac9c07a2dd8069f47bb76bed117ff834b5e714ed78c68f051"
    obs=json.loads(oraw)
    assert len(obs)==1 and obs[0]["stage"]=="requires_typed_or_multiline_structural_repair"
    assert sha(rf.read("azj-parent-replay.json"))=="faac20bf5805e09845c0784401bead9882b4d4e312274771d4817e8b639c81db"
    old_span="      p4Q2PZ37AZF_refresh_invariance beta D S hDS A O hOc]\n    simp [m]\n"
    new_span="      p4Q2PZ37AZF_refresh_invariance beta D S hDS A O hOc]\n    simp [m, mu]\n"
    assert oldsrc.decode().count(old_span)==1
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert oldsrc.decode().replace(old_span,new_span).encode()==revised
    assert blob(revised)==pack["groups"][0]["candidates"][0]["blob"]
    def headers(b):
        return [re.split(r"\s*:=",x,maxsplit=1)[0] for x in re.split(r"(?m)(?=^theorem p4Q2PZ37AZK_)",b.decode())[1:]]
    assert headers(oldsrc)==headers(revised)
    assert re.findall(rb"(?m)^#print axioms .+$",oldsrc)==re.findall(rb"(?m)^#print axioms .+$",revised)
    proof={"head":r1["head"],"run":r1["run"],"job":r1["job"],"terminal":True,"full_index_verified":21,"compact_files_verified":17,"nested_crc":4,"full_original_downloaded_in_this_run":True,"target_contract_preserved":True,"protected_axioms":protected,"old_blob":blob(oldsrc),"revised_blob":blob(revised),"revised_sha256":sha(revised),"observed_obstruction":"finite refresh invariance leaves integrals under definitionally equal measures Single and mu","typed_repair":"unfold the local mu in the exact centered zero-mean proof span","mcp_trial_performed":False}
    (out/"azk-r1-repair-replay.json").write_text(json.dumps(proof,sort_keys=True,indent=2)+"\n")
    print("AZK_R1_REPAIR_REPLAY_SUCCESS",json.dumps(proof,sort_keys=True),flush=True)
