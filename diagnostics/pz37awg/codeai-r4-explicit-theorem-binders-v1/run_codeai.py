#!/usr/bin/env python3
"""AWG native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37awg/codeai-r4-explicit-theorem-binders-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AWG_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AWGNativeR4"/cid').replace('rec={"group":"AVL"','rec={"group":"AWG"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the fixed genuine dependent-leg contraction target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve the actual AWF dependent contraction and supported Haar kernels. Use finite dependent assignments and delta support to prove the complete no-repeat schedule equals the joint weighted sum. Use original signed periodic plaquette boundary occurrences, preserve repeated physical links, and prove genuine channel-resolved equality and the exact affected plaquette bound.").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AWF/AWE/AWC/AVW/AVH/AUJ, actual signed periodic lattice incidence and exact local proof observations").replace("AVK canonical cache is independently certified","AWF canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair is restricted to exact proof bodies or the diagnosed binder-scope reorganization retaining all original logical parameters")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AWG-R4-candidate").replace("r9-generator-from-mcp-observation","r4-explicit-theorem-binders").replace("avl-r9-generator-","awg-r4-").replace("AVL-"+'"','AWG-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AWG:actual-signed-lattice-incidence").replace("AVL:exact-generator-diagnostic","AWG:exact-source-feedback").replace("AVK:exact-synthesis-index","AWF:actual-dependent-leg-contraction").replace("avl-r14-feedback","awg-r4-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the fixed 16-path canonical source observation inventory.
native=replace_one(native,'"maximum_observed_paths":12,',"\"maximum_observed_paths\":16,")
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==16 and set(native_files)==set(pack["baseline_blobs"]), "exact AWG observation inventory differs")\n    op=obs.seal({')
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":len(intent_text.encode("utf-8")),')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    require(len(intent_text.encode("utf-8"))<=1048576,"HOLD_INTENT_BUDGET")\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
src=replace_one(src,'(?:def|theorem|abbrev) (p4Q2PZ37AWG_', '(?:structure|inductive|def|theorem|abbrev) (p4Q2PZ37AWG_')
def require_snapshot_budget(root,pack,native_files):
    b=pack["codeai_repair"]["snapshot_budget"]
    require(set(native_files)==set(pack["baseline_blobs"]) and len(native_files)==b["path_count"],"snapshot paths differ")
    require(all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),"snapshot blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"] and 0<size<=1048576,"snapshot budget differs")
    print("CODEAI_AWG_EXACT_SNAPSHOT_BYTES",size,flush=True)

exec(compile(src,str(R14),"exec"),globals())

def assemble(root,pack,template):
    cfg=pack["codeai_repair"]
    recipe=(root/cfg["recipe_path"]).read_bytes()
    require(warm.blob(recipe)==cfg["recipe_blob"],"recipe bytes differ")
    require(warm.blob(template)==cfg["candidate_blob"],"target bytes differ")
    recipes=json.loads(recipe)
    text=template.decode()
    require(set(recipes)==set(cfg["slots"]),"recipe inventory differs")
    for slot in cfg["slots"]:
        mark="__SLOT_"+slot+"__"
        require(text.count(mark)==1,"target slot differs")
        body=recipes[slot]
        require(isinstance(body,str) and body.strip(),"empty proof recipe")
        anchor=re.search(r"(?m)^( +)"+re.escape(mark)+r"$",text)
        require(anchor is not None,"recipe indentation anchor differs")
        indent=anchor.group(1)
        text=text.replace(mark,body.replace("\n","\n"+indent),1)
    require("__SLOT_" not in text and warm.source_contract(text)==warm.source_contract(template.decode()),"target contract changed")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",text),"forbidden source")
    return text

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
    with tempfile.TemporaryDirectory(prefix="awg-static-",dir=root/"diagnostics") as temp:
        path=Path(temp)/"Candidate.lean"
        path.write_bytes(raw)
        for script in ("audit_lean_source_integrity.py","audit_changed_lean_preflight.py"):
            subprocess.run([sys.executable,str(root/"scripts"/script),str(path.relative_to(root))],cwd=root,check=True)
        require(path.read_bytes()==raw,"preflight changed source")
    print("CODEAI_AWG_EXACT_STATIC_PREFLIGHT_SUCCESS "+sha(raw),flush=True)

def checkpoint_r1(root,pack,group,template):
    cfg=pack["codeai_repair"]
    raw=(root/cfg["r1_source_path"]).read_bytes()
    sr=(root/cfg["r1_summary_path"]).read_bytes()
    er=(root/cfg["r1_observation_path"]).read_bytes()
    require(raw.decode()==assemble(root,pack,template),"R1 recipe assembly differs")
    require(warm.blob(raw)==cfg["r1_source_blob"] and warm.blob(sr)==cfg["r1_summary_blob"] and warm.blob(er)==cfg["r1_observation_blob"],"R1 evidence blob differs")
    summ=json.loads(sr);ev=json.loads(er);rec=summ["records"][0]
    require(sha(sr)==ev["job_log_summary_sha256"] and sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"]==rec["blob"],"R1 job log and source binding differs")
    require(ev["run_id"]==47467115333 and ev["job_id"]==145506592574 and ev["artifact_id"]==15909023129 and summ["head"]==ev["source_head"]=="6f867f90b321c011106be32a1a939a4e897e1220" and summ["baseline_commit"]==pack["baseline_commit"]==ev["canonical_head"],"R1 provenance differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==ev["mcp_calls"]==1 and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R1 gate differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];ds=cov["all_diagnostics"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["complete"] is True and cov["observed_scope"]==[1,298] and cov["last_audit_line"]==298 and cov["accounted_declarations"]==cov["expected_declarations"]==20 and [row["name"] for row in cov["rows"]]==group["declarations"],"R1 coverage differs")
    require(ds==ev["all_terminal_diagnostics"]==rec["mcp_diagnostics"] and len(ds)==4 and sum(d["severity"]=="error" for d in ds)==2 and sum(d["severity"]=="warning" for d in ds)==2,"R1 diagnostics differ")
    require([d for d in ds if d["severity"]=="error"]==complete_errors(rec,raw),"R1 actionable errors differ")
    affected=[row for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]
    require([row["name"] for row in affected]==ev["affected"] and len(affected)==9,"R1 affected inventory differs")
    require(all("sorryAx" in (row["axioms"] or []) for row in affected) and sum(bool(row["diagnostics"]) for row in affected)==3,"R1 audit classification differs")
    tr=summ["internal_repair_transitions"]
    require(len(tr)==1 and tr[0]["native_status"]=="ready" and tr[0]["new_helper_sha256"]==sha(raw),"R1 native emission differs")
    return raw,rec,ev

def exact_pin_sum_fix(raw,rec,pack):
    cfg=pack["codeai_repair"];ev=json.loads(Path(cfg["r1_observation_path"]).read_bytes())
    require_full_failure_observation(rec)
    ds=rec["full_source_evaluation"]["all_diagnostics"]
    require(sha(raw)==rec["sha256"]==ev["source_sha256"] and warm.blob(raw)==ev["source_blob"] and ds==ev["all_terminal_diagnostics"],"R1 exact repair binding differs")
    require(len(ds)==4 and {(d["line"],d["severity"]) for d in ds}=={(56,"error"),(81,"warning"),(95,"error")} and any("motive is not type correct" in d["message"] for d in ds) and any("made no progress" in d["message"] for d in ds),"root obstruction differs")
    require([e["kind"] for e in ev["exact_edits"]]==["explicit_pin_branch","unused_simp_arguments","dependent_if_simp"],"repair inventory differs")
    result=raw.decode()
    for e in ev["exact_edits"]:
        a,b=e["old_text"],e["new_text"]
        require(a!=b and result.count(a)==1,"exact repair anchor differs")
        result=result.replace(a,b,1)
    require(len(result.splitlines())==ev["expected_repair_lines"] and warm.source_contract(result)==warm.source_contract(raw.decode()),"R2 target contract differs")
    require(result.encode()==Path(cfg["r2_source_path"]).read_bytes() and sha(result)==cfg["expected_r2_sha256"]==ev["expected_repair_sha256"] and warm.blob(result.encode())==cfg["expected_r2_blob"]==ev["expected_repair_blob"],"R2 exact source differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",result),"forbidden repaired source")
    return result.encode()

def checkpoint_r2(root,pack,group,template):
    cfg=pack["codeai_repair"]
    r1,r1rec,_=checkpoint_r1(root,pack,group,template)
    a1=exact_pin_sum_fix(r1,r1rec,pack)
    a2=(root/cfg["r2a2_source_path"]).read_bytes()
    sr=(root/cfg["r2_summary_path"]).read_bytes()
    er=(root/cfg["r2_observation_path"]).read_bytes()
    require(warm.blob(a2)==cfg["r2a2_source_blob"] and warm.blob(sr)==cfg["r2_summary_blob"] and warm.blob(er)==cfg["r2_observation_blob"],"R2 evidence blob differs")
    summ=json.loads(sr);ev=json.loads(er)
    require(sha(sr)==ev["job_log_summary_sha256"] and ev["run_id"]==47467929837 and ev["job_id"]==145509303881 and ev["artifact_id"]==15911165112 and summ["head"]==ev["source_head"]=="f1c31a31fd6975a5584e2434bac7502b77bae41c" and summ["baseline_commit"]==pack["baseline_commit"]==ev["canonical_head"],"R2 provenance differs")
    require(len(summ["records"])==2 and summ["mcp_calls"]==ev["mcp_calls"]==6 and len(summ["internal_repair_transitions"])==2,"R2 history differs")
    require(a1.decode().count("  unfold p4Q2PZ37AWG_pin\n  simp only [hp]\n")==1 and a2.decode()==a1.decode().replace("  unfold p4Q2PZ37AWG_pin\n  simp only [hp]\n","  unfold p4Q2PZ37AWG_pin\n  aesop\n",1),"R2 failed local repair differs")
    for raw,rec,expected in zip((a1,a2),summ["records"],ev["candidates"]):
        require(sha(raw)==rec["sha256"]==expected["source_sha256"] and warm.blob(raw)==rec["blob"]==expected["source_blob"] and rec["candidate"]==expected["candidate"],"R2 candidate binding differs")
        require(rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R2 gate differs")
        require_full_failure_observation(rec)
        cov=rec["full_source_evaluation"];ds=cov["all_diagnostics"]
        require(cov["terminal"] is True and cov["partial"] is False and cov["complete"] is True and cov["observed_scope"]==[1,300] and cov["last_audit_line"]==300 and cov["accounted_declarations"]==cov["expected_declarations"]==20 and [row["name"] for row in cov["rows"]]==group["declarations"],"R2 coverage differs")
        require(ds==expected["all_terminal_diagnostics"]==rec["mcp_diagnostics"]==complete_errors(rec,raw) and len(ds)==1 and ds[0]["severity"]=="warning" and ds[0]["line"]==91 and "linter.unusedSectionVars" in ds[0]["message"],"R2 warning differs")
        require(all(row["axioms"] is not None and set(row["axioms"])<={"Classical.choice","Quot.sound","propext"} for row in cov["rows"]) and sum(row["status"]=="DIAGNOSTIC_PRESENT" for row in cov["rows"])==1,"R2 audit classification differs")
    require(summ["internal_repair_transitions"][0]["new_helper_sha256"]==sha(a1) and summ["internal_repair_transitions"][1]["new_helper_sha256"]==sha(a2),"R2 transition differs")
    require(ev["selected_repair_input"]=="AWGR2A1","repair input selection differs")
    return a1,summ["records"][0],a2,ev

def exact_section_fix(raw,rec,pack):
    cfg=pack["codeai_repair"];ev=json.loads(Path(cfg["r2_observation_path"]).read_bytes())
    require_full_failure_observation(rec)
    require(sha(raw)==rec["sha256"]==ev["candidates"][0]["source_sha256"] and rec["full_source_evaluation"]["all_diagnostics"]==ev["candidates"][0]["all_terminal_diagnostics"],"R3 exact observation differs")
    require([e["kind"] for e in ev["exact_edits"]]==["name_section_instances","retain_original_section_instances"],"R3 edit inventory differs")
    result=raw.decode()
    for e in ev["exact_edits"]:
        a,b=e["old_text"],e["new_text"]
        require(a!=b and result.count(a)==1,"R3 repair anchor differs")
        result=result.replace(a,b,1)
    require(len(result.splitlines())==ev["expected_repair_lines"] and warm.source_contract(result)==warm.source_contract(raw.decode()),"R3 theorem contract differs")
    require(result.encode()==Path(cfg["r3_source_path"]).read_bytes() and sha(result)==cfg["expected_r3_sha256"]==ev["expected_repair_sha256"] and warm.blob(result.encode())==cfg["expected_r3_blob"]==ev["expected_repair_blob"],"R3 exact source differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|\bomit\b",result),"forbidden source or omitted assumptions")
    return result.encode()

def checkpoint_r3(root,pack,group,template):
    cfg=pack["codeai_repair"]
    r2,r2rec,_,_=checkpoint_r2(root,pack,group,template)
    a1=exact_section_fix(r2,r2rec,pack)
    a2=(root/cfg["r3a2_source_path"]).read_bytes()
    sr=(root/cfg["r3_summary_path"]).read_bytes()
    er=(root/cfg["r3_observation_path"]).read_bytes()
    require(warm.blob(a2)==cfg["r3a2_source_blob"] and warm.blob(sr)==cfg["r3_summary_blob"] and warm.blob(er)==cfg["r3_observation_blob"],"R3 evidence blob differs")
    summ=json.loads(sr);ev=json.loads(er)
    require(sha(sr)==ev["job_log_summary_sha256"] and ev["run_id"]==47469601785 and ev["job_id"]==145514758543 and ev["artifact_id"]==15911975162 and summ["head"]==ev["source_head"]=="0ea6467fdddee87ad5df3552a097483bdb709821" and summ["baseline_commit"]==pack["baseline_commit"]==ev["canonical_head"],"R3B provenance differs")
    require(len(summ["records"])==2 and len(ev["candidates"])==2 and summ["mcp_calls"]==ev["mcp_calls"]==6 and len(summ["internal_repair_transitions"])==2,"R3 history differs")
    require(a1.decode().count("  unfold p4Q2PZ37AWG_pin\n  simp only [hp]\n")==1 and a2.decode()==a1.decode().replace("  unfold p4Q2PZ37AWG_pin\n  simp only [hp]\n","  unfold p4Q2PZ37AWG_pin\n  aesop\n",1),"R3 failed tactic repair differs")
    for raw,rec,expected in zip((a1,a2),summ["records"],ev["candidates"]):
        require(sha(raw)==rec["sha256"]==expected["source_sha256"] and warm.blob(raw)==rec["blob"]==expected["source_blob"] and rec["candidate"]==expected["candidate"],"R3 candidate binding differs")
        require(rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R3 gate differs")
        require_full_failure_observation(rec)
        cov=rec["full_source_evaluation"];ds=cov["all_diagnostics"]
        require(cov["terminal"] is True and cov["partial"] is False and cov["complete"] is True and cov["observed_scope"]==[1,301] and cov["last_audit_line"]==301 and cov["accounted_declarations"]==cov["expected_declarations"]==20 and [row["name"] for row in cov["rows"]]==group["declarations"],"R3 coverage differs")
        require(ds==expected["all_terminal_diagnostics"]==rec["mcp_diagnostics"]==complete_errors(rec,raw) and len(ds)==1 and ds[0]["severity"]=="warning" and ds[0]["line"]==92 and "linter.unusedSectionVars" in ds[0]["message"] and "instE" in ds[0]["message"] and "instI" in ds[0]["message"],"R3 warning differs")
        require(all(row["axioms"] is not None and set(row["axioms"])<={"Classical.choice","Quot.sound","propext"} for row in cov["rows"]) and sum(row["status"]=="DIAGNOSTIC_PRESENT" for row in cov["rows"])==1,"R3 audit classification differs")
    require(summ["internal_repair_transitions"][0]["new_helper_sha256"]==sha(a1) and summ["internal_repair_transitions"][1]["new_helper_sha256"]==sha(a2),"R3 transition differs")
    require(ev["selected_repair_input"]=="AWGR3A1","R4 input selection differs")
    return a1,summ["records"][0],a2,ev

def r4_contract(text,pack):
    ev=json.loads(Path(pack["codeai_repair"]["r3_observation_path"]).read_bytes())
    h=ev["explicit_header"];prior=ev["original_header"]
    require(text.count(h)==1 and prior not in text,"explicit theorem binder inventory differs")
    require(text.count("section Finite\nvariable {E : Type} [instE : DecidableEq E] {I : E → Type} [instI : ∀ e, Fintype (I e)]")==2 and text.count("end Finite\n")==2,"finite section scope differs")
    require("include instE instI in" not in text,"failed inclusion retained")
    return warm.source_contract(text.replace(h,prior,1))

def exact_binder_fix(raw,rec,pack):
    cfg=pack["codeai_repair"];ev=json.loads(Path(cfg["r3_observation_path"]).read_bytes())
    require_full_failure_observation(rec)
    require(sha(raw)==rec["sha256"]==ev["candidates"][0]["source_sha256"] and rec["full_source_evaluation"]["all_diagnostics"]==ev["candidates"][0]["all_terminal_diagnostics"],"R4 exact observation differs")
    require([e["kind"] for e in ev["exact_edits"]]==["explicit_theorem_binders","restore_unchanged_section_context"],"R4 edit inventory differs")
    result=raw.decode()
    for e in ev["exact_edits"]:
        a,b=e["old_text"],e["new_text"]
        require(a!=b and result.count(a)==1,"R4 repair anchor differs")
        result=result.replace(a,b,1)
    require(len(result.splitlines())==ev["expected_repair_lines"] and r4_contract(result,pack)==warm.source_contract(raw.decode()),"R4 normalized theorem contract differs")
    require(result.encode()==Path(cfg["r4_source_path"]).read_bytes() and sha(result)==cfg["expected_r4_sha256"]==ev["expected_repair_sha256"] and warm.blob(result.encode())==cfg["expected_r4_blob"]==ev["expected_repair_blob"],"R4 exact source differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|\bomit\b",result),"forbidden source or omitted assumptions")
    return result.encode()

def diagnostic_helper_edit(failure):
    if failure.stage=="exact_theorem_binders":
        raw=failure.raw;rec=failure.record
        new=exact_binder_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r3_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"all_r3_candidates":ev["candidates"],"selected_input":ev["selected_repair_input"],"exact_edits":ev["exact_edits"],"result_sha256":sha(new),"old_source_replayed":False,"section_assumptions_retained_as_explicit_theorem_binders":True,"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION"})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_theorem_binders","error":complete_errors(rec,raw)[0],"covered_slots":["MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_pin_univ"],"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
    if failure.stage=="exact_section_contract":
        raw=failure.raw;rec=failure.record
        new=exact_section_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r2_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"all_r2_candidates":ev["candidates"],"selected_input":ev["selected_repair_input"],"exact_edits":ev["exact_edits"],"result_sha256":sha(new),"old_source_replayed":False,"section_assumptions_retained":True,"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION"})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_section_contract","error":complete_errors(rec,raw)[0],"covered_slots":["MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_pin_univ"],"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
    if failure.stage=="exact_pin_sum":
        raw=failure.raw;rec=failure.record
        new=exact_pin_sum_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r1_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"source_sha256":sha(raw),"all_diagnostics":ev["all_terminal_diagnostics"],"affected_declarations":ev["affected"],"classification":ev["classification"],"exact_edits":ev["exact_edits"],"result_sha256":sha(new),"old_source_replayed":False,"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION"})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_pin_sum","error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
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
    if failure.stage=="initial":
        text=assemble(failure.root,failure.pack,failure.raw); error=None
        covered=failure.pack["codeai_repair"]["slots"]
    else:
        text,covered=batch(failure);error=complete_errors(failure.record,failure.raw)[0]
    return {"old_text":failure.raw.decode(),"new_text":text,"rule":"immutable_typed_recipe" if failure.stage=="initial" else "all_observed_mcp_batch","error":error,"covered_slots":covered,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}

def evaluate_awg(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AWG"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        old,old_rec,a2,ev=checkpoint_r3(root,pack,group,template)
        prior=output/"R1-complete-history";prior.mkdir(exist_ok=False)
        for key,name in (("source","Candidate.lean"),("summary","job-log-summary.json"),("observation","terminal-observation.json")):
            (prior/name).write_bytes((root/cfg["r1_"+key+"_path"]).read_bytes())
        for rev in (2,3):
            history=output/("R"+str(rev)+"-complete-history");history.mkdir(exist_ok=False)
            for key,name in (("source","AWGR"+str(rev)+"A1.lean"),("a2_source","AWGR"+str(rev)+"A2.lean"),("summary","job-log-summary.json"),("observation","terminal-observation.json")):
                pathkey="r"+str(rev)+"a2_source_path" if key=="a2_source" else "r"+str(rev)+"_"+key+"_path"
                (history/name).write_bytes((root/cfg[pathkey]).read_bytes())
                if name.endswith(".lean"): seen.add(sha((history/name).read_bytes()))
        seen.add(sha((prior/"Candidate.lean").read_bytes()))
        print("CODEAI_AWG_R4_R3_COMPLETE_REUSED "+json.dumps({"r3_run":ev["run_id"],"candidates":2,"declarations_per_candidate":20,"mcp_calls":6,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R0";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="exact_theorem_binders",record=old_rec,raw=old,helper=old,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AWGR4ExactTheoremBinders")
        require(raw==exact_binder_fix(old,old_rec,pack),"native repair differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            static_preflight(root,raw)
            cid="AWGR4A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWG"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AWG.lean").write_bytes(raw);warm.require_exact_source(green/"AWG.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWG"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AWGRepair"+str(i+1))
            require(r4_contract(raw.decode(),pack)==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r4.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    new=assemble(root,pack,raw).encode()
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==20,"exact declaration inventory differs")
    old,rec,a2,ev=checkpoint_r3(root,pack,group,raw)
    fixed=exact_binder_fix(old,rec,pack)
    require(r4_contract(fixed.decode(),pack)==warm.source_contract(raw.decode()),"R4 normalized contract differs")
    static_preflight(root,fixed)
    print("CODEAI_AWG_R4_HOST_REGRESSION PASS: recipe, target contract, exact static audit, audit inventory and partial barrier; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_awg
    raise SystemExit(warm.main())
