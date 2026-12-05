#!/usr/bin/env python3
"""AWL native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37awl/codeai-r6-fiber-card-transport-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AWL_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AWLNativeR6"/cid').replace('rec={"group":"AVL"','rec={"group":"AWL"')
# The pinned native synthesis boundary admits initial recipes and genuine
# terminal-feedback repairs. An initial target has no fabricated error.
start=src.index("def native_helper_repair(")
end=src.index("\ndef native_proof_repair(",start)
native=src[start:end]
def replace_one(s,a,b):
    assert s.count(a)==1,"native adapter anchor differs: "+a[:80]
    return s.replace(a,b,1)
native=replace_one(native,'errors=complete_errors(failure.record,failure.raw)','errors=[] if failure.stage=="initial" else complete_errors(failure.record,failure.raw)')
native=replace_one(native,'"failed_helper_utf8":failure.helper.decode(),"failed_helper_sha256":sha(failure.helper),','"prior_source_utf8":failure.helper.decode(),"prior_source_sha256":sha(failure.helper),')
native=replace_one(native,'"actual_failed_source_sha256":sha(failure.raw)','"actual_input_sha256":sha(failure.raw)')
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the fixed labelled multiplicity counting target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve actual AWK multiplicity image, physical degrees, mixed Haar/Dirac moments and coefficients. Construct the labelled Sigma space and equivalence from each actual profile with fiber bijections to all global label bijections. Prove profile exhaustion, factorial count and exact degree-grouped factorial weights without assuming a multinomial count or volume-uniform estimates.").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AWK/AWJ/AWI/AWH, pinned Mathlib Equiv.ofFiberEquiv, Fintype.card_equiv, Fintype.card_pi, Fintype.card_sigma, Nat.multinomial_spec and exact local proof observations").replace("AVK canonical cache is independently certified","AWK canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair is restricted to exact proof bodies; initial recipes preserve declarations")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AWL-R6-candidate").replace("r9-generator-from-mcp-observation","r6-fiber-card-transport").replace("avl-r9-generator-","awl-r6-").replace("AVL-"+'"','AWL-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AWL:actual-labelled-multiplicity-count").replace("AVL:exact-generator-diagnostic","AWL:exact-source-feedback").replace("AVK:exact-synthesis-index","AWK:actual-multiplicity-fiber-descent").replace("avl-r14-feedback","awl-r6-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the fixed 10-path canonical source observation inventory.
native=replace_one(native,'"maximum_observed_paths":12,',"\"maximum_observed_paths\":10,")
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==10 and set(native_files)==set(pack["baseline_blobs"]), "exact AWL observation inventory differs")\n    op=obs.seal({')
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":len(intent_text.encode("utf-8")),')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    require(len(intent_text.encode("utf-8"))<=1048576,"HOLD_INTENT_BUDGET")\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
src=replace_one(src,'(?:def|theorem|abbrev) (p4Q2PZ37AWL_', '(?:structure|inductive|def|theorem|abbrev) (p4Q2PZ37AWL_')
def require_snapshot_budget(root,pack,native_files):
    b=pack["codeai_repair"]["snapshot_budget"]
    require(set(native_files)==set(pack["baseline_blobs"]) and len(native_files)==b["path_count"],"snapshot paths differ")
    require(all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),"snapshot blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"] and 0<size<=1048576,"snapshot budget differs")
    print("CODEAI_AWL_EXACT_SNAPSHOT_BYTES",size,flush=True)

exec(compile(src,str(R14),"exec"),globals())

R2_EDITS = [
    ("theorem p4Q2PZ37AWL_decoration_card [NeZero n]", "-- These local instances enumerate the actual fibers; no new hypothesis is used.\nlocal instance (C : Fin k → Plaquette n) (p : Plaquette n) :\n    DecidableEq {i : Fin k // C i = p} := Classical.decEq _\n\nlocal instance (m : Plaquette n → ℕ) (p : Plaquette n) :\n    DecidableEq {z : Labels m // z.1 = p} := Classical.decEq _\n\nlocal instance (m : Plaquette n → ℕ) (p : Plaquette n) :\n    Fintype {z : Labels m // z.1 = p} :=\n  Fintype.ofEquiv (Fin (m p)) (p4Q2PZ37AWL_labelFiberEquiv m p).symm\n\ntheorem p4Q2PZ37AWL_decoration_card [NeZero n]"),
    ("    _ = Nat.factorial k := p4Q2PZ37AWL_factorial_count m h\n    _ = _ := by rw [mul_comm (Nat.multinomial Finset.univ m), Nat.multinomial_spec, h]", "    _ = Nat.factorial k := (mul_comm _ _).trans (p4Q2PZ37AWL_factorial_count m h)\n    _ = _ := by rw [Nat.multinomial_spec, h]"),
]

R3_OLD = "theorem p4Q2PZ37AWL_decoration_card [NeZero n]"
R3_NEW = "-- Explicit dependent finite-type family for Sigma cardinality.\nlocal instance awlDecorationFintype [NeZero n] (m : Plaquette n → ℕ)\n    (C : Profile k m) : Fintype (Decoration m C) := by\n  change Fintype (∀ p : Plaquette n,\n    {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p})\n  infer_instance\n\nlocal instance awlDecoratedFintype [NeZero n] (k : ℕ)\n    (m : Plaquette n → ℕ) : Fintype (Decorated k m) :=\n  @Sigma.instFintype (Profile k m) (fun C => Decoration m C)\n    (fun C => awlDecorationFintype m C) inferInstance\n\ntheorem p4Q2PZ37AWL_decoration_card [NeZero n]"

def checkpoint_r2(root,pack,group,raw):
    import zipfile,io
    cfg=pack["codeai_repair"];ev=cfg["r2_evidence"];ev1=cfg["r1_evidence"]
    arc=Path(os.environ["AWL_R2_ZIP"]).read_bytes()
    require(len(arc)==ev["zip_bytes"] and sha(arc)==ev["zip_sha256"],"R2 archive identity differs")
    with zipfile.ZipFile(io.BytesIO(arc)) as z:
        require(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"R2 ZIP CRC or duplicate names")
        for path,digest in ev["members"].items():
            require(sha(z.read(path))==digest,"R2 member differs: "+path)
        nested=z.read("R1-complete-history/AWL-R1.zip")
        require(len(nested)==ev1["zip_bytes"] and sha(nested)==ev1["zip_sha256"],"R1 nested archive identity differs")
        with zipfile.ZipFile(io.BytesIO(nested)) as old:
            require(old.testzip() is None and len(old.namelist())==len(set(old.namelist())),"R1 nested CRC differs")
            for path,digest in ev1["members"].items():
                require(sha(old.read(path))==digest,"R1 nested member differs: "+path)
            r1=old.read("AWL/AWLR1/Candidate.lean").decode()
        rebuilt=r1
        for a,b in R2_EDITS:
            require(rebuilt.count(a)==1,"R2 exact history anchor differs")
            rebuilt=rebuilt.replace(a,b,1)
        stem="AWL/AWLR2A1/"
        require(rebuilt.encode()==raw==z.read(stem+"Candidate.lean")==z.read("internal-repair/R0/GeneratedHelper.lean.txt"),"R2 source differs")
        require(warm.source_contract(raw.decode())==warm.source_contract(r1),"R1/R2 theorem contract differs")
        summ=json.loads(z.read("summary.json"));rec=json.loads(z.read(stem+"receipt.json"))
        cov=json.loads(z.read(stem+"full-source-evaluation.json"))
        ob=json.loads(z.read(stem+"mcp-observation-1.json"))["result"]["structuredContent"]["result"]
    require(summ["head"]==rec["source_head"]==ev["source_head"] and summ["baseline_commit"]==pack["baseline_commit"] and summ["mcp_calls"]==1 and summ["records"]==[rec] and not summ["winners"],"R2 summary binding differs")
    require(rec["sha256"]==sha(raw)==cfg["expected_r2_sha256"] and rec["blob"]==warm.blob(raw)==cfg["expected_r2_blob"] and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R2 failure binding differs")
    require_full_failure_observation(rec)
    require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,280] and cov["last_audit_line"]==280 and cov["expected_declarations"]==cov["accounted_declarations"]==25 and [row["name"] for row in cov["rows"]]==group["declarations"],"R2 complete coverage differs")
    require(ob["partial"] is False and ob.get("still_elaborating_lines") in (None,[]),"R2 raw observation not terminal")
    ds=cov["all_diagnostics"]
    require(ds==rec["mcp_diagnostics"]==complete_errors(rec,raw) and len(ds)==4 and [x["line"] for x in ds]==[183,185,196,197] and all(x["severity"]=="error" for x in ds),"R2 diagnostics differ")
    require(all("failed to synthesize instance of type class" in x["message"] and "Fintype" in x["message"] for x in ds),"R2 structural obstruction differs")
    require([dict(x,origin="real_lean_mcp") for x in ob["items"] if x["severity"] in ("error","warning")]==ds,"R2 raw diagnostics differ")
    require(sum(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"])==18 and sum(row["status"]=="AXIOM_OBSTRUCTION" for row in cov["rows"])==7,"R2 affected scope differs")
    require(next(row for row in cov["rows"] if row["name"].endswith("_decoration_card"))["status"]=="AXIOM_OBSERVED_STANDARD_ONLY","R2 local cardinality not established")
    return rec

def exact_dependent_fintype(raw,rec,pack):
    require_full_failure_observation(rec)
    cfg=pack["codeai_repair"]
    require(sha(raw)==rec["sha256"]==cfg["r2_evidence"]["members"]["AWL/AWLR2A1/Candidate.lean"],"R2 source binding differs")
    ds=complete_errors(rec,raw)
    require([x["line"] for x in ds]==[183,185,196,197] and all(x["severity"]=="error" and "Fintype" in x["message"] for x in ds),"R3 repair boundary differs")
    text=raw.decode()
    require(text.count(R3_OLD)==1,"R3 exact anchor differs")
    new=text.replace(R3_OLD,R3_NEW,1)
    require(warm.source_contract(new)==warm.source_contract(text),"R3 theorem contract changed")
    result=new.encode()
    require(len(new.splitlines())==292 and len(result)==12823 and sha(result)==cfg["expected_r3_sha256"] and warm.blob(result)==cfg["expected_r3_blob"],"R3 expected source differs")
    return result


def checkpoint_r3(root,pack,group,raw):
    import zipfile,io
    cfg=pack["codeai_repair"];ev=cfg["r3_evidence"]
    arc=Path(os.environ["AWL_R3_ZIP"]).read_bytes()
    require(len(arc)==ev["zip_bytes"] and sha(arc)==ev["zip_sha256"],"R3 archive identity differs")
    with zipfile.ZipFile(io.BytesIO(arc)) as z:
        require(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"R3 archive CRC or duplicate names")
        for path,digest in ev["members"].items():
            require(sha(z.read(path))==digest,"R3 member differs: "+path)
        nested=z.read("R2-complete-history/AWL-R2.zip")
        require(nested==Path(os.environ["AWL_R2_ZIP"]).read_bytes(),"nested R2 archive differs")
        with zipfile.ZipFile(io.BytesIO(nested)) as old:
            r2=old.read("AWL/AWLR2A1/Candidate.lean")
        r2rec=checkpoint_r2(root,pack,group,r2)
        stem="AWL/AWLR3A1/"
        require(exact_dependent_fintype(r2,r2rec,pack)==raw==z.read(stem+"Candidate.lean")==z.read("internal-repair/R0/GeneratedHelper.lean.txt"),"R3 exact source differs")
        summ=json.loads(z.read("summary.json"));rec=json.loads(z.read(stem+"receipt.json"))
        cov=json.loads(z.read(stem+"full-source-evaluation.json"))
        ob=json.loads(z.read(stem+"mcp-observation-1.json"))["result"]["structuredContent"]["result"]
        selection=json.loads(z.read("internal-repair/R1/repair-selection.json"))
    require(summ["head"]==rec["source_head"]==ev["source_head"] and summ["baseline_commit"]==pack["baseline_commit"] and summ["mcp_calls"]==3 and summ["records"]==[rec] and not summ["winners"],"R3 summary binding differs")
    require(rec["sha256"]==sha(raw)==cfg["expected_r3_sha256"] and rec["blob"]==warm.blob(raw)==cfg["expected_r3_blob"] and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R3 failure binding differs")
    require_full_failure_observation(rec)
    require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,292] and cov["last_audit_line"]==292 and cov["expected_declarations"]==cov["accounted_declarations"]==25 and [row["name"] for row in cov["rows"]]==group["declarations"],"R3 coverage differs")
    require(ob["partial"] is False and ob.get("still_elaborating_lines") in (None,[]),"R3 raw observation not terminal")
    ds=cov["all_diagnostics"]
    require(ds==rec["mcp_diagnostics"]==complete_errors(rec,raw) and len(ds)==1 and ds[0]["line"]==185 and ds[0]["severity"]=="error" and "Did not find an occurrence of the pattern" in ds[0]["message"] and "Fintype.card" in ds[0]["message"],"R3 diagnostic differs")
    require([dict(x,origin="real_lean_mcp") for x in ob["items"] if x["severity"] in ("error","warning")]==ds,"R3 raw diagnostics differ")
    require(sum(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"])==17 and sum(row["status"]=="AXIOM_OBSTRUCTION" for row in cov["rows"])==8,"R3 affected scope differs")
    require(not selection["edits"] and len(selection["unresolved"])==1 and selection["unresolved"][0]["line"]==185 and selection["unresolved"][0]["name"].endswith("_decoration_card"),"R3 previous proof trials differ")
    return rec

def exact_card_pi_instance(raw,rec,pack):
    require_full_failure_observation(rec)
    cfg=pack["codeai_repair"]
    require(sha(raw)==rec["sha256"]==cfg["expected_r3_sha256"],"R3 source binding differs")
    ds=complete_errors(rec,raw)
    require(len(ds)==1 and ds[0]["line"]==185 and ds[0]["severity"]=="error" and "Did not find an occurrence of the pattern" in ds[0]["message"] and "Fintype.card" in ds[0]["message"],"R4 repair boundary differs")
    text=raw.decode()
    anchor="  rw [Fintype.card_pi]\n"
    require(text.count(anchor)==1 and text.splitlines()[184]==anchor.strip("\n"),"R4 exact proof anchor differs")
    new=text.replace(anchor,"  unfold awlDecorationFintype\n"+anchor,1)
    require(warm.source_contract(new)==warm.source_contract(text),"R4 theorem contract changed")
    result=new.encode()
    require(len(new.splitlines())==293 and len(result)==12853 and sha(result)==cfg["expected_r4_sha256"] and warm.blob(result)==cfg["expected_r4_blob"],"R4 expected source differs")
    return result


def checkpoint_r4(root,pack,group,raw):
    import zipfile,io
    cfg=pack["codeai_repair"];ev=cfg["r4_evidence"]
    arc=Path(os.environ["AWL_R4_ZIP"]).read_bytes()
    require(len(arc)==ev["zip_bytes"] and sha(arc)==ev["zip_sha256"],"R4 archive identity differs")
    with zipfile.ZipFile(io.BytesIO(arc)) as z:
        require(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"R4 archive CRC or duplicate names")
        for path,digest in ev["members"].items():
            require(sha(z.read(path))==digest,"R4 member differs: "+path)
        nested=z.read("R3-complete-history/AWL-R3.zip")
        require(nested==Path(os.environ["AWL_R3_ZIP"]).read_bytes(),"nested R3 archive differs")
        with zipfile.ZipFile(io.BytesIO(nested)) as old:
            r3=old.read("AWL/AWLR3A1/Candidate.lean")
        r3rec=checkpoint_r3(root,pack,group,r3)
        stem="AWL/AWLR4A1/"
        require(exact_card_pi_instance(r3,r3rec,pack)==raw==z.read(stem+"Candidate.lean")==z.read("internal-repair/R0/GeneratedHelper.lean.txt"),"R4 exact source differs")
        summ=json.loads(z.read("summary.json"));rec=json.loads(z.read(stem+"receipt.json"))
        cov=json.loads(z.read(stem+"full-source-evaluation.json"))
        ob=json.loads(z.read(stem+"mcp-observation-1.json"))["result"]["structuredContent"]["result"]
        selection=json.loads(z.read("internal-repair/R1/repair-selection.json"))
    require(summ["head"]==rec["source_head"]==ev["source_head"] and summ["baseline_commit"]==pack["baseline_commit"] and summ["mcp_calls"]==3 and summ["records"]==[rec] and not summ["winners"],"R4 summary binding differs")
    require(rec["sha256"]==sha(raw)==cfg["expected_r4_sha256"] and rec["blob"]==warm.blob(raw)==cfg["expected_r4_blob"] and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R4 failure binding differs")
    require_full_failure_observation(rec)
    require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,293] and cov["last_audit_line"]==293 and cov["expected_declarations"]==cov["accounted_declarations"]==25 and [row["name"] for row in cov["rows"]]==group["declarations"],"R4 coverage differs")
    require(ob["partial"] is False and ob.get("still_elaborating_lines") in (None,[]),"R4 raw observation not terminal")
    ds=cov["all_diagnostics"]
    require(ds==rec["mcp_diagnostics"]==complete_errors(rec,raw) and len(ds)==1 and ds[0]["line"]==186 and ds[0]["severity"]=="error" and "Did not find an occurrence of the pattern" in ds[0]["message"] and "Fintype.card" in ds[0]["message"],"R4 diagnostic differs")
    require([dict(x,origin="real_lean_mcp") for x in ob["items"] if x["severity"] in ("error","warning")]==ds,"R4 raw diagnostics differ")
    require(sum(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"])==17 and sum(row["status"]=="AXIOM_OBSTRUCTION" for row in cov["rows"])==8,"R4 affected scope differs")
    require(not selection["edits"] and len(selection["unresolved"])==1 and selection["unresolved"][0]["line"]==186 and selection["unresolved"][0]["name"].endswith("_decoration_card"),"R4 previous proof trials differ")
    return rec

def exact_instance_transport(raw,rec,pack):
    require_full_failure_observation(rec)
    cfg=pack["codeai_repair"]
    require(sha(raw)==rec["sha256"]==cfg["expected_r4_sha256"],"R4 source binding differs")
    ds=complete_errors(rec,raw)
    require(len(ds)==1 and ds[0]["line"]==186 and ds[0]["severity"]=="error" and "Did not find an occurrence of the pattern" in ds[0]["message"] and "Fintype.card" in ds[0]["message"],"R5 repair boundary differs")
    text=raw.decode()
    old="  change Fintype.card (∀ p : Plaquette n,\n    {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}) = _\n  unfold awlDecorationFintype\n  rw [Fintype.card_pi]\n  apply Finset.prod_congr rfl\n  intro p _\n  have hc : Fintype.card {i : Fin k // C.1 i = p} = m p := congrFun C.2 p\n  have hl : Fintype.card {z : Labels m // z.1 = p} = m p := by\n    simpa using Fintype.card_congr (p4Q2PZ37AWL_labelFiberEquiv m p)\n  let e := Fintype.equivOfCardEq (hc.trans hl.symm)\n  rw [Fintype.card_equiv e, hc]\n"
    newproof="  let B : Plaquette n → Type := fun p =>\n    {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}\n  let d : DecidableEq (Plaquette n) := inferInstance\n  let f : Fintype (Plaquette n) := inferInstance\n  let g : ∀ p : Plaquette n, Fintype (B p) := fun p => by\n    change Fintype ({i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p})\n    infer_instance\n  calc\n    _ = @Fintype.card (∀ p, B p) (@Pi.instFintype (Plaquette n) B d f g) :=\n      congrArg (fun t : Fintype (Decoration m C) => @Fintype.card _ t)\n        (Subsingleton.elim _ _)\n    _ = ∏ p : Plaquette n, @Fintype.card (B p) (g p) :=\n      @Fintype.card_pi (ι := Plaquette n) (α := B) d f g\n    _ = _ := by\n      apply Finset.prod_congr rfl\n      intro p _\n      have hc : Fintype.card {i : Fin k // C.1 i = p} = m p := congrFun C.2 p\n      have hl : Fintype.card {z : Labels m // z.1 = p} = m p := by\n        simpa using Fintype.card_congr (p4Q2PZ37AWL_labelFiberEquiv m p)\n      let e := Fintype.equivOfCardEq (hc.trans hl.symm)\n      calc\n        _ = Fintype.card ({i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}) :=\n          @Fintype.card_congr (B p) _ (g p) _ (Equiv.refl _)\n        _ = _ := by rw [Fintype.card_equiv e, hc]\n"
    require(text.count(old)==1 and text.splitlines()[185]=="  rw [Fintype.card_pi]","R5 exact proof anchor differs")
    new=text.replace(old,newproof,1)
    require(warm.source_contract(new)==warm.source_contract(text),"R5 theorem contract changed")
    result=new.encode()
    require(len(new.splitlines())==306 and len(result)==13571 and sha(result)==cfg["expected_r5_sha256"] and warm.blob(result)==cfg["expected_r5_blob"],"R5 expected source differs")
    return result


def checkpoint_r5(root,pack,group,raw):
    import zipfile,io
    cfg=pack["codeai_repair"];ev=cfg["r5_evidence"]
    arc=Path(os.environ["AWL_R5_ZIP"]).read_bytes()
    require(len(arc)==ev["zip_bytes"] and sha(arc)==ev["zip_sha256"],"R5 archive identity differs")
    with zipfile.ZipFile(io.BytesIO(arc)) as z:
        require(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"R5 archive CRC or duplicate names")
        for path,digest in ev["members"].items():
            require(sha(z.read(path))==digest,"R5 member differs: "+path)
        nested=z.read("R4-complete-history/AWL-R4.zip")
        require(nested==Path(os.environ["AWL_R4_ZIP"]).read_bytes(),"nested R4 archive differs")
        with zipfile.ZipFile(io.BytesIO(nested)) as old:
            r4=old.read("AWL/AWLR4A1/Candidate.lean")
        r4rec=checkpoint_r4(root,pack,group,r4)
        stem="AWL/AWLR5A1/"
        require(exact_instance_transport(r4,r4rec,pack)==raw==z.read(stem+"Candidate.lean")==z.read("internal-repair/R0/GeneratedHelper.lean.txt"),"R5 exact source differs")
        summ=json.loads(z.read("summary.json"));rec=json.loads(z.read(stem+"receipt.json"))
        cov=json.loads(z.read(stem+"full-source-evaluation.json"))
        ob=json.loads(z.read(stem+"mcp-observation-1.json"))["result"]["structuredContent"]["result"]
        selection=json.loads(z.read("internal-repair/R1/repair-selection.json"))
    require(summ["head"]==rec["source_head"]==ev["source_head"] and summ["baseline_commit"]==pack["baseline_commit"] and summ["mcp_calls"]==3 and summ["records"]==[rec] and not summ["winners"],"R5 summary binding differs")
    require(rec["sha256"]==sha(raw)==cfg["expected_r5_sha256"] and rec["blob"]==warm.blob(raw)==cfg["candidate_blob"] and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R5 failure binding differs")
    require_full_failure_observation(rec)
    require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,306] and cov["last_audit_line"]==306 and cov["expected_declarations"]==cov["accounted_declarations"]==25 and [row["name"] for row in cov["rows"]]==group["declarations"],"R5 coverage differs")
    require(ob["partial"] is False and ob.get("still_elaborating_lines") in (None,[]),"R5 raw observation not terminal")
    ds=cov["all_diagnostics"]
    require(ds==rec["mcp_diagnostics"]==complete_errors(rec,raw) and len(ds)==1 and ds[0]["line"]==206 and ds[0]["severity"]=="error" and "Did not find an occurrence of the pattern" in ds[0]["message"] and "Fintype.card" in ds[0]["message"],"R5 diagnostic differs")
    require([dict(x,origin="real_lean_mcp") for x in ob["items"] if x["severity"] in ("error","warning")]==ds,"R5 raw diagnostics differ")
    require(sum(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"])==17 and sum(row["status"]=="AXIOM_OBSTRUCTION" for row in cov["rows"])==8,"R5 affected scope differs")
    require(not selection["edits"] and len(selection["unresolved"])==1 and selection["unresolved"][0]["line"]==201 and selection["unresolved"][0]["name"].endswith("_decoration_card"),"R5 previous proof trials differ")
    return rec

def exact_fiber_card_transport(raw,rec,pack):
    require_full_failure_observation(rec)
    cfg=pack["codeai_repair"]
    require(sha(raw)==rec["sha256"]==cfg["expected_r5_sha256"],"R5 source binding differs")
    ds=complete_errors(rec,raw)
    require(len(ds)==1 and ds[0]["line"]==206 and ds[0]["severity"]=="error" and "Did not find an occurrence of the pattern" in ds[0]["message"] and "Fintype.card" in ds[0]["message"],"R6 repair boundary differs")
    text=raw.decode()
    old="      calc\n        _ = Fintype.card ({i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}) :=\n          @Fintype.card_congr (B p) _ (g p) _ (Equiv.refl _)\n        _ = _ := by rw [Fintype.card_equiv e, hc]\n"
    newproof="      let I : Type := {i : Fin k // C.1 i = p}\n      let J : Type := {z : Labels m // z.1 = p}\n      let di : DecidableEq I := Classical.decEq _\n      let dj : DecidableEq J := Classical.decEq _\n      let fi : Fintype I := by\n        change Fintype {i : Fin k // C.1 i = p}\n        infer_instance\n      let fj : Fintype J := by\n        change Fintype {z : Labels m // z.1 = p}\n        infer_instance\n      have hi : @Fintype.card I fi = m p := by\n        calc\n          _ = Fintype.card {i : Fin k // C.1 i = p} :=\n            congrArg (fun t : Fintype I => @Fintype.card I t) (Subsingleton.elim _ _)\n          _ = _ := hc\n      calc\n        _ = @Fintype.card (I ≃ J) (@Equiv.instFintype I J di dj fi fj) :=\n          congrArg (fun t : Fintype (I ≃ J) => @Fintype.card _ t) (Subsingleton.elim _ _)\n        _ = Nat.factorial (@Fintype.card I fi) :=\n          @Fintype.card_equiv I J di dj fi fj e\n        _ = _ := congrArg Nat.factorial hi\n"
    require(text.count(old)==1 and text.splitlines()[205]=="        _ = _ := by rw [Fintype.card_equiv e, hc]","R6 exact proof anchor differs")
    new=text.replace(old,newproof,1)
    require(warm.source_contract(new)==warm.source_contract(text),"R6 theorem contract changed")
    result=new.encode()
    require(len(new.splitlines())==323 and len(result)==14307 and sha(result)==cfg["expected_r6_sha256"] and warm.blob(result)==cfg["expected_r6_blob"],"R6 expected source differs")
    return result

def batch(failure):
    rec=failure.record; raw=failure.raw; client=failure.client; path=failure.path; out=failure.output
    require_full_failure_observation(rec)
    errors=complete_errors(rec,raw)
    full=rec["direct_full_source_evaluation"] if rec["failure_stage"]=="direct_lean" else rec["full_source_evaluation"]
    structural=[d for d in full["all_diagnostics"] if any(k in str(d.get("message","")).lower() for k in
      ("unknown identifier","unknown constant","unexpected token","invalid field","invalid atom","quot_precheck","ambiguous term","application type mismatch","failed to synthesize","timeout","maximum recursion depth"))]
    warm.write_json(out/"structural-obstruction-classification.json",{"source_sha256":sha(raw),"all_terminal_diagnostics":full["all_diagnostics"],"structural":structural})
    require(not structural,"HOLD_STRUCTURAL_OBSTRUCTION_REQUIRES_EXACT_TYPED_REPAIR")
    cov=rec["direct_full_source_evaluation"] if rec["failure_stage"]=="direct_lean" else rec["full_source_evaluation"]
    rel=str(path.relative_to(client.root))
    groups={}
    missing=[]
    for d in errors:
        hits=[row for row in cov["rows"] if row["declaration_line"]<=d.get("line",-1)<=row["end_line"]]
        if len(hits)!=1:
            missing.append({"error":d,"reason":"no exact declaration"});continue
        groups.setdefault(hits[0]["name"],[]).append(d)
    observed=[]
    for i,(name,ds) in enumerate(groups.items()):
        lines=sorted({choose_tactic_line(raw.decode(),d.get("line")) for d in ds},key=lambda x:x or 0)
        for line in lines:
            if not isinstance(line,int) or line<=0:
                missing.append({"name":name,"errors":ds,"reason":"no bounded tactic line"});continue
            sub=out/("slot-"+str(i+1)+"-"+str(line));sub.mkdir(parents=True,exist_ok=False)
            try:
                goal=query(client,"lean_goal",{"file_path":rel,"line":line},sub/"goal.json")
                trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,
                    "snippets":["assumption","simp","aesop","rfl","simpa"]},sub/"trials.json")
                warm.require_exact_source(path,sha(raw))
                observed.append({"name":name,"line":line,"errors":ds,"goal":goal,"trials":trials})
            except Exception as exc:
                missing.append({"name":name,"line":line,"reason":type(exc).__name__+": "+str(exc)[:1000]})
    warm.write_json(out/"all-proof-repair-observations.json",{"observations":observed,"unresolved":missing})
    require(not missing and observed,"HOLD_ALL_ERROR_GROUPS_REQUIRE_OBSERVATION")
    # Every reported group has been examined. Choose only exact line edits
    # with actual zero remaining goals and no diagnostics.
    old=raw.decode().splitlines(keepends=True); edits={}; unresolved=[]
    for item in observed:
        line=item["line"]; current=old[line-1]
        ind=re.match(r"^( +)",current)
        if not ind or len(ind[1])<2 or not current.endswith("\n") or len(current)>180:
            unresolved.append({"name":item["name"],"line":line,"reason":"not a bounded proof line"});continue
        chosen=None
        for option in item["trials"].get("items",[]):
            snippet=option.get("snippet")
            if snippet not in {"assumption","simp","aesop","rfl","simpa"} or option.get("timed_out") is not False or option.get("goals")!=[] or not isinstance(option.get("diagnostics"),list) or any(d.get("severity") in ("error","warning") for d in option["diagnostics"] if isinstance(d,dict)):
                continue
            new=ind[1]+snippet+"\n"
            if new==current:continue
            rule={"expected_sha256":sha(raw),"old_text":current,"new_text":new,"reason":"actual MCP zero-goal local trial"}
            try:
                trial=patch_source(raw.decode(),rule)
                if warm.source_contract(trial)!=warm.source_contract(raw.decode()):continue
            except Exception:continue
            chosen=new;break
        if chosen is None:unresolved.append({"name":item["name"],"line":line,"reason":"no admitted local trial"})
        elif line in edits and edits[line]!=chosen:unresolved.append({"name":item["name"],"line":line,"reason":"conflicting repair"})
        else:edits[line]=chosen
    warm.write_json(out/"repair-selection.json",{"edits":edits,"unresolved":unresolved})
    require(not unresolved and edits,"HOLD_UNADMITTED_BATCH_REPAIR")
    new=old[:]
    for line,replacement in edits.items():new[line-1]=replacement
    text="".join(new)
    require(text!=raw.decode() and warm.source_contract(text)==warm.source_contract(raw.decode()),"batch contract changed")
    return text,[x["name"] for x in observed]

def static_preflight(root,raw):
    import subprocess
    import tempfile
    require(warm.blob((root/"scripts/audit_changed_lean_preflight.py").read_bytes())=="1d168a54dee7d6e5548ebc53b3011215b2a6fd94","static auditor changed")
    with tempfile.TemporaryDirectory(prefix="awl-static-",dir=root/"diagnostics") as temp:
        path=Path(temp)/"Candidate.lean"
        path.write_bytes(raw)
        for script in ("audit_lean_source_integrity.py","audit_changed_lean_preflight.py"):
            subprocess.run([sys.executable,str(root/"scripts"/script),str(path.relative_to(root))],cwd=root,check=True)
        require(path.read_bytes()==raw,"preflight changed source")
    print("CODEAI_AWL_EXACT_STATIC_PREFLIGHT_SUCCESS "+sha(raw),flush=True)

def diagnostic_helper_edit(failure):
    if failure.stage=="exact_fiber_card_transport":
        raw=failure.raw;rec=failure.record
        new=exact_fiber_card_transport(raw,rec,failure.pack)
        ds=complete_errors(rec,raw)
        names=[x["name"] for x in rec["full_source_evaluation"]["rows"] if x["status"]=="AXIOM_OBSTRUCTION"]
        warm.write_json(failure.output/"structural-repair.json",{"all_diagnostics":ds,"source_sha256":sha(raw),"result_sha256":sha(new),"root_obstructions":["fiber Equiv cardinality instance mismatch after successful Pi cardinality transport"],"old_source_replayed":False})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"exact_observed_fiber_card_transport","error":ds[0],"covered_slots":names,"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
    if failure.stage!="initial":
        require_full_failure_observation(failure.record)
        ds=complete_errors(failure.record,failure.raw)
        if ds and all(d.get("severity")=="warning" and "linter.unnecessarySeqFocus" in d.get("message","") for d in ds):
            lines=failure.raw.decode().splitlines(keepends=True)
            edited=set()
            names=[]
            cov=failure.record["direct_full_source_evaluation"] if failure.record["failure_stage"]=="direct_lean" else failure.record["full_source_evaluation"]
            for d in ds:
                no=d["line"]; require(0<no<=len(lines) and no not in edited,"warning line differs")
                current=lines[no-1]
                require(current.count(" <;> ")==1 and current.lstrip()!=current,"warning syntax not bounded")
                rows=[row for row in cov["rows"] if row["declaration_line"]<=no<=row["end_line"]]
                require(len(rows)==1,"warning declaration scope differs")
                lines[no-1]=current.replace(" <;> ","; ",1)
                edited.add(no); names.append(rows[0]["name"])
            new="".join(lines)
            require(warm.source_contract(new)==warm.source_contract(failure.raw.decode()),"warning normalization changes contract")
            warm.write_json(failure.output/"warning-normalization.json",{"all_diagnostics":ds,"source_sha256":sha(failure.raw),"result_sha256":sha(new),"lines":sorted(edited)})
            return {"old_text":failure.raw.decode(),"new_text":new,"rule":"exact_observed_seq_focus","error":ds[0],"covered_slots":names,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}
    text,covered=batch(failure);error=complete_errors(failure.record,failure.raw)[0]
    return {"old_text":failure.raw.decode(),"new_text":text,"rule":"all_observed_mcp_batch","error":error,"covered_slots":covered,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}

def evaluate_awl(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AWL"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        old_rec=checkpoint_r5(root,pack,group,template)
        prior=output/"R5-complete-history";prior.mkdir(exist_ok=False)
        (prior/"AWL-R5.zip").write_bytes(Path(os.environ["AWL_R5_ZIP"]).read_bytes())
        seen.add(sha(template))
        seen.add(cfg["r1_evidence"]["members"]["AWL/AWLR1/Candidate.lean"])
        seen.add(cfg["expected_r2_sha256"])
        seen.add(cfg["expected_r3_sha256"])
        seen.add(cfg["expected_r4_sha256"])
        print("CODEAI_AWL_R6_R1_R2_R3_R4_R5_COMPLETE_REUSED "+json.dumps({"r1_run":47509362011,"r2_run":47510244067,"r3_run":47511235526,"r4_run":47513359458,"r5_run":47514407315,"declarations":25,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R0";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="exact_fiber_card_transport",record=old_rec,raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AWLR6FiberCardTransport")
        require(raw==exact_fiber_card_transport(template,old_rec,pack),"native exact repair differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            static_preflight(root,raw)
            cid="AWLR6A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWL"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AWL.lean").write_bytes(raw);warm.require_exact_source(green/"AWL.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWL"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AWLRepair"+str(i+1))
            require(warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r6.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    rec=checkpoint_r5(root,pack,group,raw)
    new=exact_fiber_card_transport(raw,rec,pack)
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    static_preflight(root,new)
    print("CODEAI_AWL_R6_HOST_REGRESSION PASS: exact R1/R2/R3/R4/R5 archives, complete terminal observation, explicit fiber cardinal transport and unchanged theorem contract; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_awl
    raise SystemExit(warm.main())
