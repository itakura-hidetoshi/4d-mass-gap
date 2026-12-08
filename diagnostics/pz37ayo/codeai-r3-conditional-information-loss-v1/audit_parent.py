#!/usr/bin/env python3
"""Rebind actual AYN Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYN_CACHE_RECEIPT"])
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
# Replay the actual failed R1 evidence, not a regenerated stand-in.
r1head="8c418d95aecb28ca07a41fb3af4301ec131109a6"
r1run=48168561225
r1job=147840096330
r1=read("/actions/runs/"+str(r1run))
job=read("/actions/jobs/"+str(r1job))
assert r1["head_sha"]==r1head and r1["status"]=="completed" and r1["conclusion"]=="failure"
assert job["run_id"]==r1run and job["status"]=="completed" and job["conclusion"]=="failure"
assert any(x["name"]=="Re-evaluate exact AYN Sandbox and independent artifacts" and x["conclusion"]=="failure" for x in job["steps"])
assert any(x["name"]=="Evaluate full source before any CodeAI repair; MCP first and direct Lean second" and x["conclusion"]=="skipped" for x in job["steps"])
with archive("AYO-R1-original.zip",16220756754,50729302,"ea992ba6fab5e22a762ff75a797a0eaaeb68263e92e00723ec24bc42d0b8f98c",r1run,r1head) as failed:
    assert failed.read("fixed-head.txt").decode().strip()==r1head
    prior_pack=failed.read("fixed-pack.json")
    assert blob(prior_pack)=="c994c9a5a1047391f58cca7bfccf298ec27fb322"
    assert json.loads(prior_pack)["groups"][0]["candidates"][0]["blob"]=="16ccb3efa8ff5af990cc4827b3af875d003a3859"
    assert set(failed.namelist())=={"AYN-sandbox.zip","AYN-independent.zip","AYN-publication.zip","AYN-independent-log.zip","fixed-head.txt","fixed-pack.json"}
    with zipfile.ZipFile(io.BytesIO(failed.read("AYN-sandbox.zip"))) as prior:
        assert prior.testzip() is None
        data=prior.read("AYM-publication.zip")
        assert len(data)==2997 and sha(data)=="87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51"
        assert len("87672657804aff3d72647d47b37923b9df03af13831bd10e88b73b5d91c51")==61 and sha(data)!="87672657804aff3d72647d47b37923b9df03af13831bd10e88b73b5d91c51"
        with archive("AYM-publication-original.zip",16213018192,2997,"87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51",48157561212,"0ef91e1c541b01eddfd24897b9b7f13ae448f14a") as original:
            assert (out/"AYM-publication-original.zip").read_bytes()==data
            assert set(original.namelist())=={"verified-receipt.json","published-receipt.json"}
    prior_archives={n:sha(failed.read(n)) for n in failed.namelist() if n.endswith(".zip")}
replay={"failed_head":r1head,"failed_run":r1run,"failed_job":r1job,"failed_artifact":16220756754,"failed_stage":"parent_evidence","math_evaluation":"not_executed","candidate_blob":"16ccb3efa8ff5af990cc4827b3af875d003a3859","prior_digest":"87672657804aff3d72647d47b37923b9df03af13831bd10e88b73b5d91c51","corrected_digest":"87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51","prior_size":3130,"corrected_size":2997,"original_byte_equality":True,"prior_archives":prior_archives}
(out/"ayo-r1-repair-replay.json").write_text(json.dumps(replay,sort_keys=True,indent=2)+"\n")
print("AYO_R1_FAILURE_REPLAY_SUCCESS",json.dumps(replay,sort_keys=True),flush=True)

with archive("AYN-sandbox.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYN-independent.zip",ci["independent_artifact"],449743,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYN-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYN-independent-log.zip",16218407796,207742,"bdfd6108550afca60d0b71ae42c7b70cb0b4404f354ffc1c6268cdffd28e04f3",ci["independent_run"],ci["formal_head"]) as log:
    for n,digest in prior_archives.items():
        assert sha((out/n).read_bytes())==digest,n
    pub=json.loads(p.read("published-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    v=json.loads(p.read("verified-receipt.json"))
    assert all(pub[k]==val for k,val in v.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7603 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="d1095fa64d5979946389f937af8af796717a0621e59adc481cfaa33c856839ce"
    assert all(pub[k]==val for k,val in independent.items())
    assert len(independent["files"])==8
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    green=s.read("GREEN/AYN.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    assert src==green==s.read("AYN/AYNR1A0/Candidate.lean")
    assert sha(src)==parent["source_sha256"] and blob(src)==parent["source_blob"]
    assert sha(s.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    rec=json.loads(s.read("GREEN/receipt.json"))
    assert s.read("fixed-head.txt").decode().strip()==parent["head"]
    assert rec["source_head"]==parent["head"] and rec["sha256"]==sha(src)
    assert rec["gate_order"]==["real_lean_mcp","direct_lean","output"]
    assert rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS" and rec["exit_code"]==0
    assert rec["mcp_called"] and rec["direct_called"]
    audit=independent["audit"]
    assert len(audit)==21 and sum(not x for x in audit.values())==4 and all(set(x) in (set(),{"Classical.choice","Quot.sound","propext"}) for x in audit.values())
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full_source_evaluation","direct_full_source_evaluation"):
        cov=rec[key]
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,253] and not cov["all_diagnostics"]
        assert {r["name"]:r["axioms"] for r in cov["rows"]}==audit
    raw=json.loads(s.read("AYN/AYNR1A0/mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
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
    assert collect(re.findall(pattern,s.read("AYN/AYNR1A0/direct.log").decode()))==audit
    assert collect(re.findall(pattern,log.read("lean-fast.log").decode()))==audit
    for filename,digest,size in (
        ("AYM-independent-log.zip","93b187819dfa165b128956e8e561e104e6c0b58a88eb897d33e5ffac3b67a63d",207273),
        ("AYM-independent.zip","444fd9f73399220ed9b6c8fd7fef9f553e94d98efccf7e831315640a34cb572c",443174),
        ("AYM-publication.zip","87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51",2997),
        ("AYM-sandbox.zip","4473c7dfbeb73a8f3dc99db7b3dff5b8f520579014f1e68d88767d83b3c1de05",49202825)):
        data=s.read(filename)
        assert sha(data)==digest,filename
        assert len(data)==size,filename
        with zipfile.ZipFile(io.BytesIO(data)) as z: assert z.testzip() is None
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert len(d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean"))==ci["expected_olean_bytes"]

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"historical_archives":4,"r1_failure_replay":replay}
(out/"ayn-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYO_PARENT_ACTUAL_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)

# Replay R2 terminal observation before admitting only the three proof-end edits.
r2head="21526cd9cb39daa4149f78199ee5224acdeef3fd"
r2run=48169639738
r2job=147843907413
r2=read("/actions/runs/"+str(r2run))
job2=read("/actions/jobs/"+str(r2job))
assert r2["head_sha"]==r2head and r2["status"]=="completed" and r2["conclusion"]=="failure"
assert job2["run_id"]==r2run and job2["status"]=="completed" and job2["conclusion"]=="failure"
assert any(x["name"]=="Re-evaluate exact AYN Sandbox and independent artifacts" and x["conclusion"]=="success" for x in job2["steps"])
assert any(x["name"]=="Evaluate full source before any CodeAI repair; MCP first and direct Lean second" and x["conclusion"]=="failure" for x in job2["steps"])
with archive("AYO-R2-original.zip",16221459236,101499388,"6f901ea8858e87c89fc3f7d6750a453a81b1dbdecdcbd0f6ea8c062f394f8489",r2run,r2head) as failed2:
    assert failed2.read("fixed-head.txt").decode().strip()==r2head
    assert blob(failed2.read("fixed-pack.json"))=="5ac5f23edd7e6c1327b79fb3c46668fbacb7cb09"
    prevpack=json.loads(failed2.read("fixed-pack.json"))
    assert prevpack["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    assert prevpack["groups"][0]["candidates"][0]["blob"]=="16ccb3efa8ff5af990cc4827b3af875d003a3859"
    assert prevpack["baseline_blobs"]==pack["baseline_blobs"] and prevpack["imports"]==pack["imports"] and prevpack["codeai_repair"]==pack["codeai_repair"]
    for n in ("AYM-publication-original.zip","AYN-independent-log.zip","AYN-independent.zip","AYN-publication.zip","AYN-sandbox.zip","AYO-R1-original.zip"):
        assert failed2.read(n)==(out/n).read_bytes(),n
    pref="AYO/AYOR1A0/"
    old=failed2.read(pref+"Candidate.lean")
    assert blob(old)=="16ccb3efa8ff5af990cc4827b3af875d003a3859" and sha(old)=="bba68cc0183ee489bc34bf79c5521b2b10bb6fd355ce03b970c1e6506d8f0519"
    pins={"fixed-pack.json":"afcdf106718ea30660c994d369756b26e5aa279dc298fdc693e84da8ac58f0ba",pref+"full-source-evaluation.json":"943dd81ae4a14a79897c902c71013914bbb97418ef478ee0cdf7fd68a31c99c7",pref+"mcp-observation-1.json":"9c57b82a07aac72ae9320f6cc5d6302839ae11a92edf4d951f37f2bb58ce85ff",pref+"receipt.json":"2738ffd58a96dcdd7901a0336ed1dfda326f13084dcf671a2d961766a0c78d30","internal-repair/AYOR1A0/whole-source-repair-plan.json":"a64d858ed5eeea6a0bc218cc16e4593e53c247569145f8c92106602b6d67996e","observed-axiom-preservation.json":"2319569f3ffe0eddee1d4dba2fbcc5494f063c7b0f7ccb9e03fe672376abd449"}
    for n,digest in pins.items():
        assert sha(failed2.read(n))==digest,n
    cov=json.loads(failed2.read(pref+"full-source-evaluation.json"))
    assert cov["terminal"] and cov["complete"] and cov["observed_scope"]==[1,196] and cov["accounted_declarations"]==7 and cov["source_sha256"]==sha(old)
    raw=json.loads(failed2.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
    assert sorted((x["line"],x["severity"]) for x in cov["all_diagnostics"])==[(79,"error"),(81,"error"),(116,"error")]
    assert all("unsolved goals" in x["message"] for x in cov["all_diagnostics"])
    previous=json.loads(failed2.read(pref+"receipt.json"))
    assert previous["failure_stage"]=="real_lean_mcp" and previous["direct_called"] is False
    protected=json.loads(failed2.read("observed-axiom-preservation.json"))["axioms"]
    assert protected=={"MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_jensen_gap":["Classical.choice","Quot.sound","propext"]}
    assert {x["name"]:x["axioms"] for x in cov["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}==protected
    edits=[["        rw [integral_condExp hg.comap_le, integral_map hg.aemeasurable hqM.aestronglyMeasurable]\n","        rw [integral_condExp hg.comap_le, integral_map hg.aemeasurable hqM.aestronglyMeasurable]\n        rfl\n"],["        rw [toReal_klDiv_eq_integral_klFun h.1, toReal_klDiv_eq_integral_klFun ha]\n","        rw [toReal_klDiv_eq_integral_klFun h.1, toReal_klDiv_eq_integral_klFun ha]\n        rfl\n"],["    rw [integral_condExp hg.comap_le, toReal_klDiv_eq_integral_klFun (klDiv_ne_top_iff.mp hf).1]\n","    rw [integral_condExp hg.comap_le, toReal_klDiv_eq_integral_klFun (klDiv_ne_top_iff.mp hf).1]\n    rfl\n"]]
    revised=old.decode()
    for before,after in edits:
        assert revised.count(before)==1
        revised=revised.replace(before,after,1)
    seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert revised.encode()==seed and blob(seed)==pack["groups"][0]["candidates"][0]["blob"]=="a890383de5c44ed16beca0991ba3217f0e3d7ad9"
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYO_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(old.decode()))==7 and targets(old.decode())==targets(revised)
    assert re.findall(r"(?m)^import .*|^#print axioms .*",old.decode())==re.findall(r"(?m)^import .*|^#print axioms .*",revised)
r2_replay={"failed_head":r2head,"failed_run":r2run,"failed_job":r2job,"failed_artifact":16221459236,"scope":[1,196],"diagnostic_lines":[79,81,116],"classifications":{"clean":1,"direct":2,"dependency":4,"unobserved":0},"protected_axioms":protected,"edits":edits,"old_blob":blob(old),"new_blob":blob(seed),"old_sha256":sha(old),"new_sha256":sha(seed),"targets_preserved":7,"direct_called":False}
(out/"ayo-r2-repair-replay.json").write_text(json.dumps(r2_replay,sort_keys=True,indent=2)+"\n")
print("AYO_R2_FAILURE_REPLAY_SUCCESS",json.dumps(r2_replay,sort_keys=True),flush=True)
