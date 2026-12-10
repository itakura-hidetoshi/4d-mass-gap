#!/usr/bin/env python3
"""Rebind actual AZM Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZM_CACHE_RECEIPT"])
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

with archive("AZM-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AZM-independent.zip",ci["independent_artifact"],551263,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AZM-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AZM-independent-log.zip",16463667362,212737,"838409bb287429b6681640fcf5dac9276264a8cbe053be14de5469292b1774d5",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7684 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="a42a93ac378959f9a2ec1aecec74585f7c8698dc72f07913d7af6f71098e1a0d"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AZM.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AZM/AZMR1A0/"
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
    assert len(audit)==15 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,261] and cov["accounted_declarations"]==15 and not cov["all_diagnostics"]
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
    with archive("AZM-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="09fe830fe93fb77ef416cfd0e2f48ab555a754ad"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AZM":sha(src)} and len(summary["records"])==1
    assert summary["records"][0]["sha256"]==sha(src) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert len(trans)==1 and trans[0]["candidate"]=="AZMR1A0" and trans[0]["source_sha256"]==sha(src)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prevraw=s.read("azl-parent-replay.json")
    assert sha(prevraw)=="001b9066317d7d013d00378f9f00e64e60d6b16148ec5f7ed275cbcd66713717"
    prev=json.loads(prevraw)
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="87302e920ef6788f78342cf4a4f87a0038a646da"
    assert prev["axiom_count"]==13 and len(prev["parent_axioms"])==13 and prev["verified_files"]==8
    assert prev["full_index_verified"]==26 and prev["compact_files_verified"]==21
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]
    assert sha(s.read(pref+"receipt.json"))=="79473d413833aef2663fe57be7b921f39349735d6579523b6484b6a1cbd4fc79"
    assert sum(1 for f in index if not f["included"] and f["path"].endswith(".zip"))==4

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"azm-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZN_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)


# Re-evaluate the actual failed R1 before any new MCP or direct Lean evaluation.
r1=cfg["prior_semantic_failure"]
run1=read("/actions/runs/"+str(r1["run"]))
job1=read("/actions/jobs/"+str(r1["job"]))
assert run1["head_sha"]==r1["head"] and run1["status"]=="completed" and run1["conclusion"]=="failure"
assert job1["run_id"]==r1["run"] and job1["status"]=="completed" and job1["conclusion"]=="failure"
with archive("AZN-r1-compact.zip",r1["compact"]["artifact"],r1["compact"]["bytes"],r1["compact"]["digest"],r1["run"],r1["head"]) as rc, archive("AZN-r1-full.zip",r1["full"]["artifact"],r1["full"]["bytes"],r1["full"]["digest"],r1["run"],r1["head"],retain=False) as rf:
    idx=json.loads(rc.read("full-evidence-index.json"))
    assert len(idx)==27 and len({x["path"] for x in idx})==27
    assert set(rf.namelist())=={x["path"] for x in idx}
    assert set(rc.namelist())=={"full-evidence-index.json"}|{x["path"] for x in idx if x["included"]}
    assert sum(x["included"] for x in idx)==23
    nested=0
    for x in idx:
        data=rf.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert rc.read(x["path"])==data
        elif x["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as zz: assert zz.testzip() is None
            nested+=1
    assert nested==4 and rf.read("fixed-head.txt").decode().strip()==r1["head"]
    hashes={"AZN/AZNR1A0/full-source-evaluation.json":"218db88c380406b72bc3ec7a71cfe701d060cb5fe51fe77844e54b972f752cfb","AZN/AZNR1A0/mcp-observation-1.json":"a940070622eb239fa30d76a5cf00eed0043840179c6e73041d7bc186519bb449","AZN/AZNR1A0/receipt.json":"233eeff9c327d2d21cc65b91ae3949ba63921aceeb67681b6fe1044d21acddaf","azm-parent-replay.json":"7ad1ef22068c020f205bf792c2a63db623babd7663f52c5025808360d5f40cd4","internal-obstructions.json":"ab2ef3c00eb60181edb10bffb8eb0f7eb8dd9129e8ff74bd3ba116760dc4712d","internal-repair/AZNR1A0/line-76/goal.json":"ab4e5131e2755bc2d9e7a7933b044afe12b827c7e2e38847a707ddaba2039542","internal-repair/AZNR1A0/line-76/trials.json":"4c0bb332a938e5d2d06ee23cdc5e84cde92f6ddf8b2eff012e707ca875028d1e","internal-repair/AZNR1A0/line-82/goal.json":"7057dc9b1db776126e526c6de766c983c12fdaf2d0d1d60cd388c54aa03d17fc","internal-repair/AZNR1A0/line-82/trials.json":"4a6a6f71a57567a61f44ad4fdfdf7e5078ca58dfc09c5455a32e5c0cc6f2b758","internal-repair/AZNR1A0/line-90/goal.json":"6fafced7f0083d49c0ea49c329c988bb6a6433784bd9d6162b871471250351e5","internal-repair/AZNR1A0/line-90/trials.json":"eda51e8fe83113e26d7103515d3d9849e6f99181093baa007faa2a341cab8987","internal-repair/AZNR1A0/whole-source-repair-plan.json":"ad1a6e89f4b1136eeb462bc7c3cd99ff5ab7d041f18bc15439060a6e4c6cd464","observed-axiom-preservation.json":"0ff1d8b9dc33358ec9eeed6a81dee96f54d71d4f95061935acb8818d380668cc","summary.json":"da0212e3dbd2aa4bab7fa82167be9a0c0a0e6a93023714b25c5d858eb4e774c9"}
    for fn,digest in hashes.items(): assert sha(rf.read(fn))==digest,fn
    ss=json.loads(rf.read("summary.json"))
    assert ss["head"]==r1["head"] and ss["baseline_commit"]==pack["baseline_commit"]
    assert ss["mcp_calls"]==7 and ss["mcp_client_starts"]==1 and not ss["winners"] and len(ss["records"])==1
    assert ss["internal_loop_obstruction"]=="HOLD: bounded admissible repair routes exhausted"
    pref="AZN/AZNR1A0/"
    oldsrc=rf.read(pref+"Candidate.lean")
    assert blob(oldsrc)==r1["source_blob"] and sha(oldsrc)==r1["source_sha256"] and len(oldsrc.splitlines())==282
    cov=json.loads(rf.read(pref+"full-source-evaluation.json"))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,282] and cov["accounted_declarations"]==17 and cov["source_sha256"]==sha(oldsrc)
    diag=cov["all_diagnostics"]
    assert len(diag)==7 and all(d["severity"]=="error" for d in diag)
    assert sorted(d["line"] for d in diag)==[41,44,68,76,82,90,144]
    assert any("Unknown identifier" in d["message"] and "ProbabilityTheory.integral_comp" in d["message"] for d in diag)
    protected=json.loads(rf.read("observed-axiom-preservation.json"))["axioms"]
    assert len(protected)==r1["protected_count"]==6 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    rows={x["name"]:x for x in cov["rows"]}
    prefix="MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_"
    assert set(protected)=={prefix+x for x in ["operator_pair","operator_positive","operator_snd","operator_symmetric","power","power_shift"]}
    assert all(rows[k]["axioms"]==v and not rows[k]["diagnostics"] for k,v in protected.items())
    rec=json.loads(rf.read(pref+"receipt.json"))
    assert rec["sha256"]==sha(oldsrc) and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    mp=json.loads(rf.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(mp["content"][0]["text"])
    assert payload==mp["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
    trials=0
    for line in (76,82,90):
        g=json.loads(rf.read("internal-repair/AZNR1A0/line-"+str(line)+"/goal.json"))["result"]
        assert json.loads(g["content"][0]["text"])==g["structuredContent"] and g["structuredContent"]["goals_before"]
        tr=json.loads(rf.read("internal-repair/AZNR1A0/line-"+str(line)+"/trials.json"))["result"]
        assert json.loads(tr["content"][0]["text"])==tr["structuredContent"]
        items=tr["structuredContent"]["items"]
        assert len(items)==8 and all(x["goals"] or any(d["severity"] in ("error","warning") for d in x["diagnostics"]) for x in items)
        trials+=len(items)
    assert trials==24
    plan=json.loads(rf.read("internal-repair/AZNR1A0/whole-source-repair-plan.json"))
    assert plan["source_sha256"]==sha(oldsrc) and plan["scope"]==[1,282] and plan["source_contract_preserved"]
    assert plan["protected_axioms"]==protected and plan["all_diagnostics"]==diag
    direct={prefix+x for x in ["operator_cont","scan_integral","scan_fst","scan_snd","operator_invariance"]}
    assert {k for k,v in plan["classifications"].items() if v=="direct"}==direct
    assert len(json.loads(rf.read("internal-obstructions.json")))==4
    edits=[["  by_cases hS : S.Nonempty\n  · simp only [p4Q2PZ37AZM_operator,if_pos hS]\n    exact continuous_const.mul (continuous_finset_sum _ (fun e _ =>\n      p4Q2PZ37AZF_refresh_cont beta {e} f hf))\n  · simpa only [p4Q2PZ37AZM_operator,if_neg hS] using hf\n","  by_cases hS : S.Nonempty\n  · have he : Op beta S f = (fun U : Cfg =>\n        (S.card : ℝ)⁻¹ * ∑ e ∈ S, R beta {e} f U) := by\n      funext U\n      rw [p4Q2PZ37AZM_operator,if_pos hS]\n    rw [he]\n    exact continuous_const.mul (continuous_finset_sum _ (fun e _ =>\n      p4Q2PZ37AZF_refresh_cont beta {e} f hf))\n  · have he : Op beta S f = f := by\n      funext U\n      rw [p4Q2PZ37AZM_operator,if_neg hS]\n    rw [he]\n    exact hf\n"],["  rw [ProbabilityTheory.integral_comp hi,Kernel.const_apply]","  rw [Kernel.integral_comp hi,Kernel.const_apply]"],["  rw [p4Q2PZ37AZN_scan_integral beta S gamma _ (hf.comp continuous_fst)]","  have hc : Continuous (fun z : P => f z.1) := hf.comp continuous_fst\n  rw [p4Q2PZ37AZN_scan_integral beta S gamma (fun z : P => f z.1) hc]"],["  rw [p4Q2PZ37AZN_scan_integral beta S gamma _ (hf.comp continuous_snd)]","  have hc : Continuous (fun z : P => f z.2) := hf.comp continuous_snd\n  rw [p4Q2PZ37AZN_scan_integral beta S gamma (fun z : P => f z.2) hc]"],["  rw [p4Q2PZ37AZM_operator,if_pos hS,integral_const_mul,\n    integral_finset_sum S (fun e _ => p4Q2PZ37AZF_refresh_integrable beta {e} S A f hf)]","  have hexp (U : Cfg) : Op beta S f U =\n      (S.card : ℝ)⁻¹ * ∑ e ∈ S, R beta {e} f U := by\n    rw [p4Q2PZ37AZM_operator,if_pos hS]\n  simp_rw [hexp]\n  rw [integral_const_mul,\n    integral_finset_sum S (fun e _ => p4Q2PZ37AZF_refresh_integrable beta {e} S A f hf)]"]]
    text=oldsrc.decode()
    for before,after in edits:
        assert text.count(before)==1
        text=text.replace(before,after,1)
    revised=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert text.encode()==revised and blob(revised)==pack["groups"][0]["candidates"][0]["blob"]
    assert len(revised.splitlines())==296
    def heads(b): return [re.split(r"\s*:=",x,maxsplit=1)[0] for x in re.split(r"(?m)(?=^(?:theorem|def) p4Q2PZ37AZN_)",b.decode())[1:]]
    assert len(heads(revised))==17 and heads(oldsrc)==heads(revised)
    assert re.findall(rb"(?m)^import .+$",oldsrc)==re.findall(rb"(?m)^import .+$",revised)
    assert re.findall(rb"(?m)^#print axioms .+$",oldsrc)==re.findall(rb"(?m)^#print axioms .+$",revised)
    proof={"head":r1["head"],"run":r1["run"],"job":r1["job"],"terminal":True,"full_index_verified":27,"compact_files_verified":23,"nested_crc":4,"full_original_downloaded_in_this_run":True,"target_contract_preserved":True,"protected_axioms":protected,"old_blob":blob(oldsrc),"revised_blob":blob(revised),"revised_sha256":sha(revised),"observed_error_count":7,"observed_warning_count":0,"unsuccessful_trials":24,"typed_repair":"pointwise function expansion for continuity/invariance, exact Kernel.integral_comp namespace and typed marginal lambdas"}
    (out/"azn-r1-repair-replay.json").write_text(json.dumps(proof,sort_keys=True,indent=2)+"\n")
    print("AZN_R1_REPAIR_REPLAY_SUCCESS",json.dumps(proof,sort_keys=True),flush=True)
