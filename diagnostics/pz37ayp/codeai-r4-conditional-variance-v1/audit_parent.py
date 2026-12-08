#!/usr/bin/env python3
"""Rebind actual AYO Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYO_CACHE_RECEIPT"])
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

with archive("AYO-sandbox.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYO-independent.zip",ci["independent_artifact"],472421,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYO-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYO-independent-log.zip",16224412359,207828,"98db5a64309204d18657a6b765b39055dd1aa24ef0921c59fcbcd1bb5ff5a4dd",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7607 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="6d556385bb51a49573c43b4d753f6c76ad8f905d1d7b5b5e04e9f722f001dcf6"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AYO.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AYO/AYOR3A0/"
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
    assert len(audit)==7 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,199] and cov["accounted_declarations"]==7 and not cov["all_diagnostics"]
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
    historical=(
        ("AYM-publication-original.zip",2997,"87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51"),
        ("AYN-independent-log.zip",207742,"bdfd6108550afca60d0b71ae42c7b70cb0b4404f354ffc1c6268cdffd28e04f3"),
        ("AYN-independent.zip",449743,"0533c0eea5f7bdc4a869f31d36c9a497802bb965bbdbb48f564ec68b6b65706d"),
        ("AYN-publication.zip",3136,"c4e6c49878b487965c959d84eff790e56944ffc58903a0604582671918d5257e"),
        ("AYN-sandbox.zip",50056284,"747fa010d6dd070b25e97a166b2095c216bdbefc5b440dcc87d00ada47b52a42"),
        ("AYO-R1-original.zip",50729302,"ea992ba6fab5e22a762ff75a797a0eaaeb68263e92e00723ec24bc42d0b8f98c"),
        ("AYO-R2-original.zip",101499388,"6f901ea8858e87c89fc3f7d6750a453a81b1dbdecdcbd0f6ea8c062f394f8489"))
    for filename,size,digest in historical:
        data=s.read(filename)
        assert re.fullmatch(r"[0-9a-f]{64}",digest) and len(data)==size and sha(data)==digest,filename
        with zipfile.ZipFile(io.BytesIO(data)) as z: assert z.testzip() is None
    with zipfile.ZipFile(io.BytesIO(s.read("AYO-R2-original.zip"))) as failed:
        assert failed.read("fixed-head.txt").decode().strip()=="21526cd9cb39daa4149f78199ee5224acdeef3fd"
        for n in failed.namelist():
            if n.endswith(".zip"): assert failed.read(n)==s.read(n),n
        old=failed.read("AYO/AYOR1A0/Candidate.lean")
        assert blob(old)=="16ccb3efa8ff5af990cc4827b3af875d003a3859"
        cov=json.loads(failed.read("AYO/AYOR1A0/full-source-evaluation.json"))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,196] and cov["accounted_declarations"]==7
        assert sorted((x["line"],x["severity"]) for x in cov["all_diagnostics"])==[(79,"error"),(81,"error"),(116,"error")]
        protected=json.loads(failed.read("observed-axiom-preservation.json"))["axioms"]
        assert len(protected)==1 and all(audit[k]==v for k,v in protected.items())
        repair=json.loads(s.read("ayo-r2-repair-replay.json"))
        assert len(repair["edits"])==3
        revised=old.decode()
        for before,after in repair["edits"]:
            assert revised.count(before)==1 and after==before+(" "* (len(before)-len(before.lstrip())))+"rfl\n"
            revised=revised.replace(before,after,1)
        assert revised.encode()==src
        targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYO_[\s\S]*?(?=\s*:=)",t)
        assert len(targets(old.decode()))==7 and targets(old.decode())==targets(revised)
    with zipfile.ZipFile(io.BytesIO(s.read("AYO-R1-original.zip"))) as failed1, zipfile.ZipFile(io.BytesIO(s.read("AYN-sandbox.zip"))) as ayn:
        assert failed1.read("AYN-sandbox.zip")==s.read("AYN-sandbox.zip")
        assert ayn.read("AYM-publication.zip")==s.read("AYM-publication-original.zip")
        assert sha(ayn.read("AYM-publication.zip"))=="87672657804aff3d72647d74e47b37923b9df03af13831bd10e88b73b5d91c51"
receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"historical_archives":len(historical),"repair_replayed":3}
(out/"ayo-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYP_PARENT_ACTUAL_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)

# Re-evaluate the entire failed R1 observation before authorizing the R2 input.
failed_head="0f31280d9ac88e1405625e436412bfe9b7e60fd5"
failed_run=48178990618
failed_job=147876680773
failed_artifact=16226209074
run=read("/actions/runs/"+str(failed_run))
job=read("/actions/jobs/"+str(failed_job))
assert run["head_sha"]==failed_head and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==failed_run and job["status"]=="completed" and job["conclusion"]=="failure"
with archive("AYP-R1-original.zip",failed_artifact,203981843,"54049e48d13f5518572635cab24fb37808a38ba17b8096a9383e8b13bb15a6f3",failed_run,failed_head) as failed:
    prefix="AYP/AYPR1A0/"
    assert failed.read("fixed-head.txt").decode().strip()==failed_head
    for n,digest in (
      ("fixed-pack.json","43292472f23dacf931339187b15c1b4fc89e975aff125a8c8c4f178d0d65a24b"),
      (prefix+"full-source-evaluation.json","1ecaceb56bf5ccf1b3adedfc367cc52d29fb5738a2bb02b414cc017564a15c8e"),
      (prefix+"mcp-observation-1.json","d9dc0510475345ea07ccfa3685079dbc428f2edaf842043e240d4335b877650c"),
      (prefix+"receipt.json","f70006ecf6b95646fd44621347ad0b2f58f15bb8ce552e2fc595f7b97d674733"),
      ("internal-repair/AYPR1A0/whole-source-repair-plan.json","d2d557c9d928f84c25c6649bd4dc0b7913371fa3c4166b05d0132d87a16fba33"),
      ("observed-axiom-preservation.json","34d14e31c97b2ed479ca7873259c91a32ca0092b339c44a080077cfe565ccf9d")):
        assert sha(failed.read(n))==digest,n
    for n in ("AYO-independent-log.zip","AYO-independent.zip","AYO-publication.zip","AYO-sandbox.zip"):
        assert failed.read(n)==(out/n).read_bytes(),n
    old=failed.read(prefix+"Candidate.lean")
    assert blob(old)=="c7238b1bbbc44c067cb1d54d61e026a32b0e249f"
    assert sha(old)=="0ac430db4a673034379c9659ebda06464dd7ef863cca155b07e6722400a21fef"
    oldpack=json.loads(failed.read("fixed-pack.json"))
    assert oldpack["groups"][0]["candidates"][0]["blob"]==blob(old)
    cov=json.loads(failed.read(prefix+"full-source-evaluation.json"))
    rec=json.loads(failed.read(prefix+"receipt.json"))
    assert rec["mcp_gate"]=="HOLD" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,214] and cov["accounted_declarations"]==7 and cov["source_sha256"]==sha(old)
    assert sorted(d["line"] for d in cov["all_diagnostics"] if d["severity"]=="error")==[53,54,84,85]
    assert sum(d["severity"]=="warning" for d in cov["all_diagnostics"])==9
    obs=json.loads(failed.read(prefix+"mcp-observation-1.json"))["result"]
    assert json.loads(obs["content"][0]["text"])==obs["structuredContent"]["result"]
    protected=json.loads(failed.read("observed-axiom-preservation.json"))["axioms"]
    assert protected=={"MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_corrected_convex":["Classical.choice","Quot.sound","propext"],"MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_variance":["Classical.choice","Quot.sound","propext"],"MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_density_square_integrable":["Classical.choice","Quot.sound","propext"]}
    assert all(next(r for r in cov["rows"] if r["name"]==k)["axioms"]==v for k,v in protected.items())
    edits=json.loads("[{\"line\":32,\"old\":\"    convert hd.hasDerivWithinAt using 1 <;> ring\",\"new\":\"    convert hd.hasDerivWithinAt using 1; ring\"},{\"line\":37,\"old\":\"    convert hd.hasDerivWithinAt using 1 <;> ring\",\"new\":\"    convert hd.hasDerivWithinAt using 1; ring\"},{\"line\":53,\"old\":\"    Integrable (p4Q2PZ37AYP_variance nu r m) nu ∧\",\"new\":\"    Integrable (p4Q2PZ37AYP_variance (mX := mX) nu r m) nu ∧\"},{\"line\":54,\"old\":\"      (0 ≤ᵐ[nu] p4Q2PZ37AYP_variance nu r m) := by\",\"new\":\"      (0 ≤ᵐ[nu] p4Q2PZ37AYP_variance (mX := mX) nu r m) := by\"},{\"line\":84,\"old\":\"    ∀ᵐ x ∂nu, (M⁻¹ / 2) * p4Q2PZ37AYP_variance nu r m x ≤\",\"new\":\"    ∀ᵐ x ∂nu, (M⁻¹ / 2) * p4Q2PZ37AYP_variance (mX := mX) nu r m x ≤\"},{\"line\":96,\"old\":\"  have hc := condExp_smul c s m\",\"new\":\"  have hc := condExp_smul (m₀ := mX) (μ := nu) c s m\"},{\"line\":128,\"old\":\"    (M⁻¹ / 2) * (∫ x, p4Q2PZ37AYP_variance nu\",\"new\":\"    (M⁻¹ / 2) * (∫ x, p4Q2PZ37AYP_variance (mX := mX) nu\"},{\"line\":146,\"old\":\"  have hle : (fun x => (M⁻¹ / 2) * p4Q2PZ37AYP_variance nu r (mY.comap g) x)\",\"new\":\"  have hle : (fun x => (M⁻¹ / 2) * p4Q2PZ37AYP_variance (mX := mX) nu r (mY.comap g) x)\"},{\"line\":152,\"old\":\"    change (M⁻¹ / 2) * p4Q2PZ37AYP_variance nu r (mY.comap g) x ≤\",\"new\":\"    change (M⁻¹ / 2) * p4Q2PZ37AYP_variance (mX := mX) nu r (mY.comap g) x ≤\"}]")
    rows=old.decode().splitlines(keepends=True)
    for edit in edits:
        k=edit["line"]-1
        assert rows[k]==edit["old"]+"\n"
        rows[k]=edit["new"]+"\n"
    repaired="".join(rows).encode()
    entry=pack["groups"][0]["candidates"][0]
    assert blob(repaired)=="333b1f77321fc5554423c46b87a37f170faa11a2"
    # Only make ambient-space instance arguments explicit; normalized statement text is identical.
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYP_[\s\S]*?(?=\s*:=)",t)
    normalized=repaired.decode().replace("p4Q2PZ37AYP_variance (mX := mX) nu","p4Q2PZ37AYP_variance nu")
    assert len(targets(old.decode()))==7 and targets(old.decode())==targets(normalized)
    assert re.findall(r"(?m)^(?:import|#print axioms) .+$",old.decode())==re.findall(r"(?m)^(?:import|#print axioms) .+$",repaired.decode())
    replay={"failed_head":failed_head,"failed_run":failed_run,"failed_job":failed_job,"failed_artifact":failed_artifact,"scope":cov["observed_scope"],"old_blob":blob(old),"new_blob":blob(repaired),"old_sha256":sha(old),"new_sha256":sha(repaired),"edits":edits,"protected_axioms":protected,"targets_preserved_after_explicit_instance_normalization":7,"direct_called":False}
    (out/"ayp-r1-repair-replay.json").write_text(json.dumps(replay,sort_keys=True,indent=2)+"\n")
    print("AYP_R1_FAILURE_REPLAY_SUCCESS",json.dumps(replay,sort_keys=True),flush=True)


# Re-evaluate the complete R2 warning-only observation before authorizing R3.
failed_head="ac18ebafdf7a40d3c375659977e6bc2558f3ce28"
failed_run=48180954643
failed_job=147883566223
failed_artifact=16228180962
run=read("/actions/runs/"+str(failed_run))
job=read("/actions/jobs/"+str(failed_job))
assert run["head_sha"]==failed_head and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==failed_run and job["status"]=="completed" and job["conclusion"]=="failure"
with archive("AYP-R2-original.zip",failed_artifact,408018493,"8f168b14bbacc283c0b056dedaeab9bae0e790dfb6447f215ce60e8420c8c776",failed_run,failed_head) as failed:
    pref="AYP/AYPR2A0/"
    assert failed.read("fixed-head.txt").decode().strip()==failed_head
    for n,digest in (
        ("fixed-pack.json","7015e55366ac3b7fac0a3230581f4132a13d5ea6caf66df544a3bb6e48355d8e"),
        (pref+"full-source-evaluation.json","e916a15076df96844dcc236374aef673fd45c7e0bd813e2cd93093965c4b755b"),
        (pref+"mcp-observation-1.json","a839b4c4aebde579a5c0787e2508aa623a35c515e91105ea921c060ef50898e8"),
        (pref+"receipt.json","8c82e27cff11e8bbbc4fef1e688777697170ad4b4a0943a7ff0671c60c267b1e"),
        ("internal-repair/AYPR2A0/whole-source-repair-plan.json","0f2c500bed814b497093bf314400f08bf76dd292c5b82af830c5e1642ea17516"),
        ("observed-axiom-preservation.json","89944ab836996d6229224ba0020e19343407f0a297cc8d39cd8b4fcf810a7908")):
        assert re.fullmatch(r"[0-9a-f]{64}",digest) and sha(failed.read(n))==digest,n
    for n in ("AYO-independent-log.zip","AYO-independent.zip","AYO-publication.zip","AYO-sandbox.zip","AYP-R1-original.zip"):
        assert failed.read(n)==(out/n).read_bytes(),n
    r2=failed.read(pref+"Candidate.lean")
    assert r2==repaired
    assert blob(r2)=="333b1f77321fc5554423c46b87a37f170faa11a2" and sha(r2)=="e244c918cc7854dd212bf05cb7ec7bdc71d1f2083d51e9444fd7d4f93783fcd5"
    prevpack=json.loads(failed.read("fixed-pack.json"))
    assert prevpack["groups"][0]["candidates"][0]["blob"]==blob(r2)
    assert prevpack["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    cov=json.loads(failed.read(pref+"full-source-evaluation.json"))
    rr=json.loads(failed.read(pref+"receipt.json"))
    assert rr["mcp_gate"]=="HOLD" and rr["failure_stage"]=="real_lean_mcp" and rr["direct_called"] is False
    assert cov["terminal"] and cov["complete"] and cov["observed_scope"]==[1,214] and cov["accounted_declarations"]==7 and cov["source_sha256"]==sha(r2)
    assert sorted((x["line"],x["severity"]) for x in cov["all_diagnostics"])==[(60,"warning"),(62,"warning")]
    assert all("Used "+chr(96)+"tac1 <;> tac2"+chr(96) in x["message"] for x in cov["all_diagnostics"])
    obs=json.loads(failed.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(obs["content"][0]["text"])
    assert payload==obs["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
    preserved=json.loads(failed.read("observed-axiom-preservation.json"))["axioms"]
    exact={name:["Classical.choice","Quot.sound","propext"] for name in pack["groups"][0]["declarations"]}
    assert preserved==exact=={row["name"]:row["axioms"] for row in cov["rows"]}
    assert all(preserved[k]==v for k,v in protected.items())
    assert sum(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"])==6
    assert sum(row["status"]=="DIAGNOSTIC_PRESENT" for row in cov["rows"])==1
    rows=r2.decode().splitlines(keepends=True)
    edits2=[]
    for n in (60,62):
        before=rows[n-1]
        assert before.count(" <;> ring")==1
        after=before.replace(" <;> ring","; ring")
        rows[n-1]=after
        edits2.append({"line":n,"old":before,"new":after})
    r3="".join(rows).encode()
    entry=pack["groups"][0]["candidates"][0]
    assert r3==Path(entry["path"]).read_bytes() and blob(r3)==entry["blob"]=="c9c3030f5650ae090d827b336caa8ca24a76c9a6"
    assert sha(r3)=="97512da00831c97672d7c590ee39656e0adf1b01aaa18cd2accdec23db2b6307"
    assert targets(r2.decode())==targets(r3.decode()) and len(targets(r3.decode()))==7
    assert re.findall(r"(?m)^(?:import|#print axioms) .+$",r2.decode())==re.findall(r"(?m)^(?:import|#print axioms) .+$",r3.decode())
    replay2={"failed_head":failed_head,"failed_run":failed_run,"failed_job":failed_job,"failed_artifact":failed_artifact,"scope":cov["observed_scope"],"old_blob":blob(r2),"new_blob":blob(r3),"old_sha256":sha(r2),"new_sha256":sha(r3),"edits":edits2,"protected_axioms":preserved,"targets_preserved":7,"direct_called":False}
    (out/"ayp-r2-repair-replay.json").write_text(json.dumps(replay2,sort_keys=True,indent=2)+"\n")
    print("AYP_R2_FAILURE_REPLAY_SUCCESS",json.dumps(replay2,sort_keys=True),flush=True)


# R3 failed before Lean evaluation: stream and bind the exact original without
# recursively embedding another 816 MB archive in the next evidence artifact.
import tempfile
r3head="2702895bafb2158b1706a33fe1a2da26a1a32395"
r3run=48184407645
r3job=147895618821
r3aid=16228801634
r3size=816144790
r3digest="d20c7923fe86e02af6f2e203013f47569dec4d07b41a1f33473a9283907623d1"
run=read("/actions/runs/"+str(r3run))
job=read("/actions/jobs/"+str(r3job))
assert run["head_sha"]==r3head and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==r3run and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert steps["Re-evaluate exact AYO Sandbox and independent artifacts"]=="failure"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="skipped"
assert steps["Preserve all candidate and cache evidence"]=="success"
a3=read("/actions/artifacts/"+str(r3aid))
assert a3["size_in_bytes"]==r3size and a3["digest"]=="sha256:"+r3digest and not a3["expired"]
assert a3["workflow_run"]["id"]==r3run and a3["workflow_run"]["head_sha"]==r3head
# Bind the original failed harness and the unique erroneous digest to its
# immutable GitHub blob; do not infer a new failure from a successful R2 replay.
import base64
failed_script=read("/git/blobs/2a57fd85b084f795c5ff223b648b05ffe4ddbf93")
assert failed_script["encoding"]=="base64"
failed_code=base64.b64decode(failed_script["content"])
assert blob(failed_code)=="2a57fd85b084f795c5ff223b648b05ffe4ddbf93"
wrong="7015e55366ac3b7fac0a3230581f4132a13d5ea6caf66df544a3bb6c48355d8e"
right="7015e55366ac3b7fac0a3230581f4132a13d5ea6caf66df544a3bb6e48355d8e"
assert failed_code.count(wrong.encode())==1
with zipfile.ZipFile(out/"AYP-R2-original.zip") as q:
    exact_pack=q.read("fixed-pack.json")
    assert sha(exact_pack)==right and blob(exact_pack)=="e24cee4a7dd63a929a2f6ddadee6e111a5931ccc"
assert wrong!=right
try:
    urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(r3aid)+"/zip",headers=headers),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
def stream_digest(f, sink=None, limit=None):
    h=hashlib.sha256()
    count=0
    while True:
        data=f.read(4*1024*1024)
        if not data: break
        count+=len(data)
        if limit is not None: assert count<=limit
        h.update(data)
        if sink is not None: sink.write(data)
    return count,h.hexdigest()
with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"],prefix="ayp-r3-replay-") as tmp:
    original=Path(tmp)/"original.zip"
    with urllib.request.urlopen(location,timeout=120) as res, original.open("wb") as dest:
        assert stream_digest(res,dest,r3size)==(r3size,r3digest)
    with zipfile.ZipFile(original) as q:
        assert q.testzip() is None
        assert q.read("fixed-head.txt").decode().strip()==r3head
        prior_pack=q.read("fixed-pack.json")
        assert blob(prior_pack)=="587401ea0e804cdb65328e212fb8c62803a09365"
        prior=json.loads(prior_pack)
        assert prior["baseline_commit"]==pack["baseline_commit"]
        assert prior["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
        assert prior["groups"][0]["candidates"][0]["blob"]==pack["groups"][0]["candidates"][0]["blob"]=="c9c3030f5650ae090d827b336caa8ca24a76c9a6"
        names=set(q.namelist())
        assert not any(n.startswith("GREEN/") or n.startswith("AYP/") for n in names)
        originals=("AYO-independent-log.zip","AYO-independent.zip","AYO-publication.zip","AYO-sandbox.zip","AYP-R1-original.zip","AYP-R2-original.zip")
        matches={}
        for n in originals:
            with q.open(n) as nested,(out/n).open("rb") as current:
                nested_pin=stream_digest(nested)
                assert nested_pin==stream_digest(current),n
                matches[n]={"bytes":nested_pin[0],"sha256":nested_pin[1]}
        for n in ("ayo-parent-replay.json","ayp-r1-repair-replay.json"):
            assert json.loads(q.read(n))==json.loads((out/n).read_bytes()),n
        prior_pack_sha=sha(prior_pack)
r3replay={"failed_head":r3head,"failed_run":r3run,"failed_job":r3job,"failed_artifact":r3aid,"failed_archive_bytes":r3size,"failed_archive_sha256":r3digest,"failed_archive_crc":"PASS","failed_pack_sha256":prior_pack_sha,"failed_harness_blob":blob(failed_code),"bad_r2_pack_digest":wrong,"correct_r2_pack_digest":right,"correct_r2_pack_blob":blob(exact_pack),"nested_archive_matches":matches,"math_evaluation":"not_executed","candidate_blob":pack["groups"][0]["candidates"][0]["blob"],"original_retained_on_github":True}
(out/"ayp-r3-repair-replay.json").write_text(json.dumps(r3replay,sort_keys=True,indent=2)+"\n")
print("AYP_R3_FAILURE_REPLAY_SUCCESS",json.dumps(r3replay,sort_keys=True),flush=True)
