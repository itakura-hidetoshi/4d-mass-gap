#!/usr/bin/env python3
"""Rebind actual AZP Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZP_CACHE_RECEIPT"])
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

with archive("AZP-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AZP-independent.zip",ci["independent_artifact"],457619,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AZP-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AZP-independent-log.zip",16492097116,213044,"7a77a3f69009d7254437a865dfcdeea884ec700ffd806161b84d7d182276785f",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7692 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="91fd57c566b8666c675023d1784a85eccc0db9195021b546cf2c9114d5a0e037"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AZP.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AZP/AZPR1A0/"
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
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,204] and cov["accounted_declarations"]==17 and not cov["all_diagnostics"]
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
    assert len(index)==25 and len({x["path"] for x in index})==25
    included=[x for x in index if x["included"] is True]
    assert len(included)==21 and set(s.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    full=parent["full_original"]
    with archive("AZP-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    summary=json.loads(s.read("summary.json"))
    assert summary["head"]==parent["head"] and summary["baseline_commit"]=="eea28de257e2e737f52229a9eff3dcb0a199e678"
    assert summary["mcp_calls"]==1 and summary["mcp_client_starts"]==1
    assert summary["winners"]=={"AZP":sha(src)} and len(summary["records"])==1
    assert any(x["sha256"]==sha(src) for x in summary["records"]) and summary["internal_loop_obstruction"] is None
    trans=json.loads(s.read("internal-transitions.json"))
    assert any(x["candidate"]=="AZPR1A0" and x["source_sha256"]==sha(src) for x in trans)
    assert json.loads(s.read("internal-obstructions.json"))==[]
    prevraw=s.read("azo-parent-replay.json")
    assert sha(prevraw)=="b886779fae5d4b55403dd2ee601f93abdcbab97eca7ae7e38fda1558325e075b"
    prev=json.loads(prevraw)
    assert prev["canonical"]==summary["baseline_commit"] and prev["source_blob"]=="7be7eaa7b20686622554938bc13636a73bf0bd90"
    assert prev["axiom_count"]==13 and len(prev["parent_axioms"])==13 and prev["verified_files"]==8
    assert prev["full_index_verified"]==27 and prev["compact_files_verified"]==22
    assert prev["full_original_downloaded_in_this_run"] and not prev["full_original_repeated_in_output"]
    assert sha(s.read(pref+"receipt.json"))=="dc9fd6302eb06c2584796be082e5d1caf02a772ca71e2f16f80a536da8fe6654"
    assert sum(1 for f in index if not f["included"] and f["path"].endswith(".zip"))==4

    # AZP had no semantic failure; AZO's failed R1 remains historical ancestor evidence.
    prior=cfg["ancestor_prior_semantic_failure"]
    assert prior["stage"]=="AZO" and sha(prevraw)==prior["parent_replay_sha256"]
    replay_raw=s.read("azo-r1-repair-replay.json")
    assert sha(replay_raw)==prior["replay_sha256"]==prev["parent_prior_replay_sha256"]
    replay=json.loads(replay_raw)
    assert all(replay[k]==prior[k] for k in ("head","run","job"))
    assert replay["terminal"] and replay["target_contract_preserved"]
    assert replay["old_blob"]==prior["source_blob"]
    assert replay["revised_blob"]==prev["source_blob"] and replay["revised_sha256"]==prev["source_sha256"]
    assert replay["observed_error_count"]==2 and replay["observed_warning_count"]==0 and replay["unsuccessful_trials"]==8
    assert len(replay["protected_axioms"])==6 and all(prev["parent_axioms"][k]==v for k,v in replay["protected_axioms"].items())
    (out/"azo-r1-repair-replay.json").write_bytes(replay_raw)

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False,"ancestor_prior_replay_sha256":prior["replay_sha256"],"ancestor_stage":"AZO","parent_first_candidate_success":True}
(out/"azp-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZQ_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)



# Replay the actual failed AZQ R1, independently of AZP and AZO.
prior=cfg["azq_r1_failure"]
run=read("/actions/runs/"+str(prior["run"]))
job=read("/actions/jobs/"+str(prior["job"]))
assert run["head_sha"]==prior["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==prior["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
assert job["name"]=="verify / warm-sandbox"
full=prior["full"]
compact=prior["compact"]
with archive("AZQ-R1-full.zip",full["artifact"],full["bytes"],full["digest"],prior["run"],prior["head"],retain=False) as oldfull, \
    archive("AZQ-R1-compact.zip",compact["artifact"],compact["bytes"],compact["digest"],prior["run"],prior["head"],retain=False) as oldcompact:
    index=json.loads(oldcompact.read("full-evidence-index.json"))
    assert len(index)==22 and len({x["path"] for x in index})==22
    assert {x["path"] for x in index}==set(oldfull.namelist())
    included={x["path"] for x in index if x["included"]}
    assert len(included)==18 and set(oldcompact.namelist())==included|{"full-evidence-index.json"}
    for x in index:
        data=oldfull.read(x["path"])
        assert len(data)==x["bytes"] and sha(data)==x["sha256"]
        if x["included"]: assert oldcompact.read(x["path"])==data
    nested=[n for n in oldfull.namelist() if n.endswith(".zip")]
    assert len(nested)==4
    for n in nested:
        with zipfile.ZipFile(io.BytesIO(oldfull.read(n))) as nestedzip:
            assert nestedzip.testzip() is None
    for n,digest in prior["hashes"].items():
        assert sha(oldfull.read(n))==digest
    assert oldfull.read("fixed-head.txt").decode().strip()==prior["head"]
    prefix="AZQ/AZQR1A0/"
    previous=oldfull.read(prefix+"Candidate.lean")
    assert sha(previous)==prior["source_sha256"] and blob(previous)==prior["source_blob"]
    cov=json.loads(oldfull.read(prefix+"full-source-evaluation.json"))
    raw=json.loads(oldfull.read(prefix+"mcp-observation-1.json"))["result"]
    actual=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==actual
    assert actual["success"] is False and actual["partial"] is False
    assert cov["complete"] and cov["terminal"] and cov["source_sha256"]==sha(previous)
    assert cov["source_lines"]==291 and cov["accounted_declarations"]==21
    assert sum(x["severity"]=="error" for x in cov["all_diagnostics"])==45
    assert sum(x["severity"]=="warning" for x in cov["all_diagnostics"])==8
    from collections import Counter
    diag=lambda d:(d["severity"],d["message"],d["line"],d["column"])
    assert Counter(map(diag,cov["all_diagnostics"]))==Counter(diag(x) for x in actual["items"] if x["severity"] in ("error","warning"))
    raw_ax={}
    for item in actual["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",item["message"],re.S)
        if m: raw_ax[m.group(1)]=sorted(x.strip() for x in m.group(2).split(","))
    assert len(raw_ax)==19 and raw_ax=={x["name"]:sorted(x["axioms"]) for x in cov["rows"] if x["axioms"] is not None}
    preserved=json.loads(oldfull.read("observed-axiom-preservation.json"))["axioms"]
    names={"MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_"+n for n in ("refreshPair","pair_fst","pair_snd")}
    assert set(preserved)==names and all(set(v)=={"Classical.choice","Quot.sound","propext"} and sorted(v)==raw_ax[k] for k,v in preserved.items())
    oldreceipt=json.loads(oldfull.read(prefix+"receipt.json"))
    assert oldreceipt["status"]=="MCP_OBSTRUCTION" and oldreceipt["direct_called"] is False
    assert oldreceipt["source_promoted"] is False and oldreceipt["memory_promoted"] is False
    obs=json.loads(oldfull.read("internal-obstructions.json"))
    assert len(obs)==25
    plan=json.loads(oldfull.read("internal-repair/AZQR1A0/whole-source-repair-plan.json"))
    assert Counter(plan["classifications"].values())=={"direct":13,"warning":5,"clean":3}
    assert plan["protected_axioms"]==preserved
    # Exactly ten explicit full applications and one typed proof term. No other edits.
    oldtext=previous.decode()
    expanded,count=re.subn(r"LTwo (?=mu\b|rho\b|\(Single beta S A\))","Lp ℝ (2 : ℝ≥0∞) ",oldtext)
    assert count==10
    before="_ = _ := Finset.sum_coe_sort S _"
    after="_ = _ := Finset.sum_coe_sort S (fun e : IE => ∫ U, BV beta {e} f U ∂Single beta S A)"
    assert expanded.count(before)==1
    expanded=expanded.replace(before,after,1)
    new=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert expanded.encode()==new and blob(new)==prior["seed_blob"]
    assert oldtext.split("def p4Q2PZ37AZQ_difference",1)[0]==expanded.split("def p4Q2PZ37AZQ_difference",1)[0]
    assert len(new.splitlines())==len(previous.splitlines())==291
    replay={"run":prior["run"],"job":prior["job"],"head":prior["head"],"source_blob":blob(previous),"source_sha256":sha(previous),"seed_blob":blob(new),"seed_sha256":sha(new),"terminal":True,"errors":45,"warnings":8,"obstructions":25,"full_index_verified":22,"compact_files_verified":18,"nested_crc":4,"raw_structured_axioms":19,"protected_axioms":preserved,"exact_notation_expansions":10,"typed_sum_proof_edits":1,"protected_prefix_identical":True,"full_archives_repeated":False,"semantic_type_equivalence":"pending_actual_R2_Lean_elaboration"}
    (out/"azq-r1-repair-replay.json").write_text(json.dumps(replay,sort_keys=True,indent=2)+"\n")
    print("AZQ_R1_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps(replay,sort_keys=True),flush=True)
