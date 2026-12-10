#!/usr/bin/env python3
"""Rebind actual AZK Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZK_CACHE_RECEIPT"])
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

with archive("AZK-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AZK-independent.zip",ci["independent_artifact"],519693,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AZK-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AZK-independent-log.zip",16443787949,212415,"0de375931fb9a11bbb7346f8a9ffb2307aa52d67e3fe8259c79f4beb1d833cef",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7679 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="f2c5c19ce00ea2e0aa93ba8f30d7fadcd974bf821235f4f78e99c0b9a93c3251"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AZK.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AZK/AZKR2A0/"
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
    assert len(audit)==13 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,307] and cov["accounted_declarations"]==13 and not cov["all_diagnostics"]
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
    with archive("AZK-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="1c7cf5089524545fb2d750fb14b04c9c027ddc4d"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AZK":sha(src)} and len(summary["records"])==1
    assert summary["records"][0]["sha256"]==sha(src) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert len(trans)==1 and trans[0]["candidate"]=="AZKR2A0" and trans[0]["source_sha256"]==sha(src)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prevraw=s.read("azj-parent-replay.json")
    assert sha(prevraw)=="faac20bf5805e09845c0784401bead9882b4d4e312274771d4817e8b639c81db"
    prev=json.loads(prevraw)
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="b52734a688dd1476ccd76c363a30fd81120b8ffb"
    assert prev["axiom_count"]==16 and len(prev["parent_axioms"])==16 and prev["verified_files"]==8
    assert prev["full_index_verified"]==26 and prev["compact_files_verified"]==21
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]
    repaired=s.read("azk-r1-repair-replay.json")
    assert sha(repaired)=="39c6e186cc948a38a9142dddf4f2571d2db0dbcf55f6d2c24598382b634de3bf"
    rr=json.loads(repaired)
    assert rr["terminal"] and rr["target_contract_preserved"] and rr["full_original_downloaded_in_this_run"]
    assert rr["run"]==48565922807 and rr["job"]==149220654582
    assert rr["revised_blob"]==blob(src) and rr["revised_sha256"]==sha(src)
    assert len(rr["protected_axioms"])==11 and all(audit[k]==v for k,v in rr["protected_axioms"].items())
    assert sha(s.read(pref+"receipt.json"))=="0c46863b42e227adf2a06ee1d197a341537cca18871cbc2823d12d05d0828f38"
    assert sum(1 for f in index if not f["included"] and f["path"].endswith(".zip"))==5

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"azk-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZL_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)


# Replay the exact failed AZL R1; warning-only axioms are retained, never waived.
r1=cfg["prior_semantic_failure"]
run1=read("/actions/runs/"+str(r1["run"]))
job1=read("/actions/jobs/"+str(r1["job"]))
assert run1["head_sha"]==r1["head"] and run1["status"]=="completed" and run1["conclusion"]=="failure"
assert job1["run_id"]==r1["run"] and job1["status"]=="completed" and job1["conclusion"]=="failure"
with archive("AZL-r1-compact.zip",r1["compact"]["artifact"],r1["compact"]["bytes"],r1["compact"]["digest"],r1["run"],r1["head"]) as rc, archive("AZL-r1-full.zip",r1["full"]["artifact"],r1["full"]["bytes"],r1["full"]["digest"],r1["run"],r1["head"],retain=False) as rf:
    idx=json.loads(rc.read("full-evidence-index.json"))
    assert len(idx)==23 and len({x["path"] for x in idx})==23
    assert set(rf.namelist())=={x["path"] for x in idx}
    assert set(rc.namelist())=={"full-evidence-index.json"}|{x["path"] for x in idx if x["included"]}
    assert sum(x["included"] for x in idx)==19
    nested=0
    for x in idx:
        data=rf.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert rc.read(x["path"])==data
        elif x["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as zz: assert zz.testzip() is None
            nested+=1
    assert nested==4 and rf.read("fixed-head.txt").decode().strip()==r1["head"]
    hashes={"summary.json":"70973d0bcec70e8a3c2c0716bceaf44f78b7dbbaca82155cf44ec5f6c664f10b","observed-axiom-preservation.json":"7a1b63e95d8d151601eb1fb4288ebd3919da2bf54ae40d3df5f72a4da13dd571","AZL/AZLR1A0/full-source-evaluation.json":"0067f90a0147c70f0f15e21ef2a4c761d577b36757625ab43946f77420a2cba5","AZL/AZLR1A0/receipt.json":"db03ac96f8ad8eea57e0aea9dbefdaa4f0233cf985f4d6fb0e77e0dbc9dcf90b","AZL/AZLR1A0/mcp-observation-1.json":"21c36530c49260605e18dfc6e80637e26a3c789e069b1a377dff9ace5400b67f","internal-repair/AZLR1A0/line-97/goal.json":"e58452d2d1e94f8c4312c5f462dcae6adcc0da003d04f02f224dd39c49104d1f","internal-repair/AZLR1A0/line-97/trials.json":"bdb45c936707cbea1b0c02d4a48458f4ffd3e9a85de48300b305482dff420f68","internal-repair/AZLR1A0/whole-source-repair-plan.json":"d90717b425ce947615d3ba3645c50fc1284014f9112aeb8e3de340eb06fc92e0","internal-obstructions.json":"b13da255731854f9ebbebc24e4d8ab42828b5d0435f292ebf8b674308fce37ea","azk-parent-replay.json":"365f145bec21c680eda447bd56bc56d056e61235d10a1191f5fc5b487160c32d"}
    for fn,digest in hashes.items(): assert sha(rf.read(fn))==digest,fn
    ss=json.loads(rf.read("summary.json"))
    assert ss["head"]==r1["head"] and ss["baseline_commit"]==pack["baseline_commit"]
    assert ss["mcp_calls"]==3 and ss["mcp_client_starts"]==1 and not ss["winners"] and len(ss["records"])==1
    assert ss["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted"
    pref="AZL/AZLR1A0/"
    oldsrc=rf.read(pref+"Candidate.lean")
    assert blob(oldsrc)==r1["source_blob"] and sha(oldsrc)==r1["source_sha256"] and len(oldsrc.splitlines())==325
    cov=json.loads(rf.read(pref+"full-source-evaluation.json"))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,325] and cov["accounted_declarations"]==13 and cov["source_sha256"]==sha(oldsrc)
    diag=cov["all_diagnostics"]
    assert len(diag)==14 and sorted(d["line"] for d in diag if d["severity"]=="error")==[97,98]
    assert sorted(d["line"] for d in diag if d["severity"]=="warning")==[28,31,40,40,40,42,43,46,77,85,121,121]
    assert any("Unknown identifier" in d["message"] and "mul_le_mul_left₀" in d["message"] for d in diag)
    protected=json.loads(rf.read("observed-axiom-preservation.json"))["axioms"]
    assert len(protected)==r1["protected_count"]==4 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    rows={x["name"]:x for x in cov["rows"]}
    prefix="MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_"
    assert set(protected)=={prefix+x for x in ["scalar_deriv","scalar_deriv2","scalar_convex","scalar_weighted"]}
    assert all(rows[k]["axioms"]==v for k,v in protected.items())
    assert all(all(d["severity"]!="error" for d in rows[k]["diagnostics"]) for k in protected)
    rec=json.loads(rf.read(pref+"receipt.json"))
    assert rec["sha256"]==sha(oldsrc) and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    mp=json.loads(rf.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(mp["content"][0]["text"])
    assert payload==mp["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
    goal=json.loads(rf.read("internal-repair/AZLR1A0/line-97/goal.json"))["result"]
    assert json.loads(goal["content"][0]["text"])==goal["structuredContent"]
    assert "hp : 0 < 2 * ((x + 2) / 3)" in goal["structuredContent"]["goals_before"][0]
    tr=json.loads(rf.read("internal-repair/AZLR1A0/line-97/trials.json"))["result"]
    assert json.loads(tr["content"][0]["text"])==tr["structuredContent"]
    items=tr["structuredContent"]["items"]
    assert len(items)==8 and all(x["goals"] or any(d["severity"] in ("error","warning") for d in x["diagnostics"]) for x in items)
    plan=json.loads(rf.read("internal-repair/AZLR1A0/whole-source-repair-plan.json"))
    assert plan["source_sha256"]==sha(oldsrc) and plan["scope"]==[1,325] and plan["source_contract_preserved"]
    assert plan["protected_axioms"]==protected and plan["all_diagnostics"]==diag
    assert plan["classifications"][prefix+"weighted_young"]=="direct"
    assert len(json.loads(rf.read("internal-obstructions.json")))==9
    edits=[[28,"    convert (hasDerivAt_const x (9 : ℝ)).fun_div hden hne using 1 <;> ring","    convert (hasDerivAt_const x (9 : ℝ)).fun_div hden hne using 1; ring"],[31,"  convert hd using 1 <;> ring","  convert hd using 1; ring"],[40,"    convert hden.pow 2 using 1 <;> simp <;> ring","    convert hden.pow 2 using 1; simp"],[42,"    convert (hasDerivAt_const x (9 : ℝ)).fun_div hden2 (pow_ne_zero 2 hne) using 1 <;>","    convert (hasDerivAt_const x (9 : ℝ)).fun_div hden2 (pow_ne_zero 2 hne) using 1;"],[43,"      field_simp [hne] <;> ring","      field_simp [hne]; ring"],[46,"  convert hd using 1 <;> ring","  convert hd using 1; ring"],[77,"    convert p4Q2PZ37AZL_scalar_deriv 1 zero_lt_one using 1 <;> norm_num","    convert p4Q2PZ37AZL_scalar_deriv 1 zero_lt_one using 1; norm_num"],[85,"    field_simp [hp.ne'] <;> ring","    field_simp [hp.ne']; ring"],[97,"  apply (mul_le_mul_left₀ hp).mp","  by_contra! hbad"],[98,"  nlinarith only [hs,sq_nonneg (|x-1|-t*((x+2)/3))]","  have hscaled := mul_lt_mul_of_pos_left hbad hp\n  nlinarith only [hs,hscaled,sq_nonneg (|x-1|-t*((x+2)/3))]"],[121,"    rw [integral_const_mul] <;> rfl","    rw [integral_const_mul]"]]
    src_lines=oldsrc.decode().split("\n")
    for i,before,after in edits:
        assert src_lines[i-1]==before,(i,src_lines[i-1])
        src_lines[i-1]=after
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert "\n".join(src_lines).encode()==revised
    assert blob(revised)==pack["groups"][0]["candidates"][0]["blob"] and len(revised.splitlines())==326
    def heads(b): return [re.split(r"\s*:=",x,maxsplit=1)[0] for x in re.split(r"(?m)(?=^theorem p4Q2PZ37AZL_)",b.decode())[1:]]
    assert heads(oldsrc)==heads(revised)
    assert re.findall(rb"(?m)^import .+$",oldsrc)==re.findall(rb"(?m)^import .+$",revised)
    assert re.findall(rb"(?m)^#print axioms .+$",oldsrc)==re.findall(rb"(?m)^#print axioms .+$",revised)
    proof={"head":r1["head"],"run":r1["run"],"job":r1["job"],"terminal":True,"full_index_verified":23,"compact_files_verified":19,"nested_crc":4,"full_original_downloaded_in_this_run":True,"target_contract_preserved":True,"protected_axioms":protected,"old_blob":blob(oldsrc),"revised_blob":blob(revised),"revised_sha256":sha(revised),"observed_error_count":2,"observed_warning_count":12,"unsuccessful_trials":8,"typed_repair":"strict-positive multiplication contradiction and square nonnegativity, remove unnecessary sequence focus and unreachable tactics"}
    (out/"azl-r1-repair-replay.json").write_text(json.dumps(proof,sort_keys=True,indent=2)+"\n")
    print("AZL_R1_REPAIR_REPLAY_SUCCESS",json.dumps(proof,sort_keys=True),flush=True)
