#!/usr/bin/env python3
"""AVV native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37avv/codeai-r4-exact-unused-section-variable-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AVV_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AVVNativeR4"/cid').replace('rec={"group":"AVL"','rec={"group":"AVV"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the fixed genuine five-edge quotient pentagon target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','Resume the complete R3 terminal observation without replay; explicitly omit the single unused automatically included section variable indicated by Lean. Retain all written hypotheses, proof bodies, linter and kernel checks. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve actual AVU quotient recouplings and all five vertex presentation bridges; compare with the genuine AVI Haar frames").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AVU/AVT/AVR/AVP/AVN/AVL/AVK/AVI/AVH definitions and actual local proof observations").replace("AVK canonical cache is independently certified","AVU canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Only the exact observed unused section variable omission is admitted at the R3 repair boundary; all written statements, proof bodies and audit names are preserved")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AVV-R4-candidate").replace("r9-generator-from-mcp-observation","r4-exact-unused-section-variable").replace("avl-r9-generator-","avv-r4-").replace("AVL-"+'"','AVV-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AVV:actual-five-edge-quotient-pentagon").replace("AVL:exact-generator-diagnostic","AVV:exact-source-feedback").replace("AVK:exact-synthesis-index","AVI:actual-AVI-pentagon").replace("avl-r14-feedback","avv-r4-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the complete 18-path canonical dependency inventory.
native=replace_one(native,'"maximum_observed_paths":12,','"maximum_observed_paths":18,')
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==18 and set(native_files)==set(pack["baseline_blobs"]), "exact AVV observation inventory differs")\n    op=obs.seal({')
# The R1 provider was never called: the pinned repository snapshot cap was too small.
# Admit only the exact measured, hash-bound canonical snapshot; no gate is bypassed.
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    sp=synth.seal({')
# Keep the full terminal observation; the exact intent size is measured per call.
# A bounded local policy admits at most 1 MiB, and never truncates evidence.
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":intent_budget,')
native=replace_one(native,'    sp=synth.seal({','    intent_budget=terminal_intent_budget(cfg,failure,intent_text)\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
exec(compile(src,str(R14),"exec"),globals())


def require_snapshot_budget(root,pack,native_files):
    cfg=pack["codeai_repair"]; b=cfg["snapshot_budget"]
    files={k:(root/b[k+"_path"]).read_bytes() for k in ("observation","summary","native_result")}
    require(all(warm.blob(v)==b[k+"_blob"] for k,v in files.items()),"R1 generator evidence changed")
    ev=json.loads(files["observation"]); summ=json.loads(files["summary"]); result=json.loads(files["native_result"])
    require(sha(files["summary"])==ev["summary_sha256"] and sha(files["native_result"])==ev["native_result_sha256"] and
        ev["artifact_bytes_verified"] is True and ev["summary_matches_job_log"] is True and
        ev["canonical_head"]==pack["baseline_commit"] and ev["source_head"]==summ["head"] and
        ev["target_blob"]==cfg["candidate_blob"] and ev["recipe_blob"]==cfg["recipe_blob"] and
        ev["codeai_pin"]==pack["codeai_pin"] and ev["candidate_generation_reached"] is False and
        summ["mcp_calls"]==0 and not summ["records"] and not summ["internal_repair_transitions"] and
        result["status"]=="blocked" and result["issues"]==["repository_snapshot_budget_exceeded"] and
        result["attempts"]==[] and result["candidates"]==[] and result["receipt"] is None,
        "R1 obstruction is not exact pre-provider failure")
    require(len(native_files)==len(pack["baseline_blobs"])==b["path_count"]==ev["path_count"]==18 and
        set(native_files)==set(pack["baseline_blobs"]) and
        all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),
        "exact observed snapshot path or blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"]==ev["exact_snapshot_bytes"]==270378 and
        b["old_limit"]==ev["old_limit"]==262144 and size-b["old_limit"]==ev["excess_bytes"]==8234,
        "fixed snapshot byte budget differs")
    print("CODEAI_AVV_R4_EXACT_SNAPSHOT_BUDGET "+json.dumps({"path_count":len(native_files),"bytes":size,
        "old_limit":b["old_limit"],"new_limit":b["exact_bytes"],"old_provider_called":False,
        "old_source_replayed":False,"math_status":"UNTESTED"},sort_keys=True),flush=True)


def terminal_intent_budget(cfg,failure,intent_text):
    if failure.stage!="initial":
        require_full_failure_observation(failure.record)
        require(complete_errors(failure.record,failure.raw),"terminal diagnostics missing")
    n=len(intent_text.encode("utf-8"))
    require(cfg["maximum_terminal_intent_bytes"]==1048576 and 0<n<=cfg["maximum_terminal_intent_bytes"],
            "HOLD_TERMINAL_INTENT_BUDGET")
    if failure.stage=="exact_capture_free_pentagon":
        require(n>262144,"R2 intent overflow no longer represented")
    print("CODEAI_AVV_R4_TERMINAL_INTENT_BUDGET "+json.dumps({"bytes":n,"old_limit":262144,
        "exact_local_limit":n,"hard_cap":cfg["maximum_terminal_intent_bytes"],"stage":failure.stage,
        "diagnostics_truncated":False},sort_keys=True),flush=True)
    return n

def normalized_contract(text):
    # The original header was not parseable. These are exact alpha/syntax
    # normalizations only, not changes to any mathematical hypothesis.
    text=text.replace("λ","τIdx").replace(
        "F23.trans F12 = (F43.trans F54).trans F15",
        "LinearEquiv.trans F23 F12 = LinearEquiv.trans (LinearEquiv.trans F43 F54) F15")
    return warm.source_contract(text)

def checkpoint_r2(root,pack,group,template):
    cfg=pack["codeai_repair"]
    hraw=(root/cfg["r2_observation_path"]).read_bytes()
    sraw=(root/cfg["r2_summary_path"]).read_bytes()
    nraw=(root/cfg["r2_native_path"]).read_bytes()
    require(warm.blob(hraw)==cfg["r2_observation_blob"] and
            warm.blob(sraw)==cfg["r2_summary_blob"] and warm.blob(nraw)==cfg["r2_native_blob"],
            "R2 evidence blobs differ")
    ev=json.loads(hraw); summ=json.loads(sraw); nat=json.loads(nraw)
    require(sha(sraw)==ev["summary_sha256"] and sha(nraw)==ev["native_result_sha256"] and
            ev["summary_blob"]==cfg["r2_summary_blob"] and ev["native_result_blob"]==cfg["r2_native_blob"] and
            ev["artifact_bytes_verified"] is True and ev["summary_matches_job_log"] is True and
            nat["status"]=="blocked" and nat["issues"]==["intent_budget_exceeded"] and
            nat["attempts"]==[] and nat["candidates"]==[] and nat["receipt"] is None and
            summ["internal_loop_obstruction"].endswith("('intent_budget_exceeded',)"),
            "R2 terminal native obstruction differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==1 and summ["internal_repair_count"]==0 and
            ev["run_id"]==47299417970 and ev["job_id"]==144927004732 and ev["artifact_id"]==15823716550 and
            ev["canonical_head"]==summ["baseline_commit"]==pack["baseline_commit"] and
            ev["source_head"]==summ["head"]=="341a3338f9bf7343706b807ea2ae4ecac38163c7","R2 history differs")
    rec=summ["records"][0]; raw=assemble(root,pack,template).encode()
    require(rec["source_head"]==ev["source_head"] and sha(raw)==rec["sha256"]==ev["source_sha256"] and
            warm.blob(raw)==rec["blob"]==ev["source_blob"],"R2 source reconstruction differs")
    tr=summ["internal_repair_transitions"]
    require(len(tr)==1 and tr[0]["native_status"]=="ready" and tr[0]["stage"]=="initial" and
            tr[0]["new_helper_sha256"]==sha(raw),"R2 native emission differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"]; ds=cov["all_diagnostics"]
    require(rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and
            rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"] and
            cov["terminal"] is True and cov["partial"] is False and
            cov["observed_scope"]==[1,494] and cov["source_lines"]==cov["last_audit_line"]==494 and
            cov["accounted_declarations"]==cov["expected_declarations"]==72 and
            [row["name"] for row in cov["rows"]]==group["declarations"] and
            len(ds)==ev["diagnostic_count"]==771 and ds==complete_errors(rec,raw) and
            all(d["severity"]=="error" for d in ds) and
            [row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and
            len(ev["affected"])==49,"R2 terminal scope differs")
    return raw,rec,ev,summ,nat

def structural_fix(raw,rec,pack):
    cfg=pack["codeai_repair"]
    require_full_failure_observation(rec)
    ev=json.loads(Path(cfg["r2_observation_path"]).read_bytes())
    require(sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"],"R2 structural repair source differs")
    ds=rec["full_source_evaluation"]["all_diagnostics"]
    edits=ev["exact_source_edits"]
    require(len(ds)==771 and [e["line"] for e in edits]==[23,87,88,193,197,201,205,209,213,242,247,276,413] and
            any(d["line"]==23 and "unexpected token 'λ'" in d["message"] for d in ds) and
            all(any(d["line"]==i and "Unknown identifier" in d["message"] for d in ds)
                for i in (193,197,201,205,209,213,242,247,276,413)),
            "R2 terminal repair scope differs")
    substitutions={23:("λ","τIdx"),87:("λ","τIdx"),88:("λ","τIdx"),
        193:("A23.trans B2","LinearEquiv.trans A23 B2"),
        197:("A34.trans B3","LinearEquiv.trans A34 B3"),
        201:("A45.trans B4","LinearEquiv.trans A45 B4"),
        205:("B5.trans (A15.trans B1)","LinearEquiv.trans B5 (LinearEquiv.trans A15 B1)"),
        209:("F45.symm","LinearEquiv.symm F45"),213:("F34.symm","LinearEquiv.symm F34"),
        242:("(F45.symm x)","((LinearEquiv.symm F45) x)"),
        247:("(F34.symm x)","((LinearEquiv.symm F34) x)"),
        276:("apply E1.injective","apply (E1).injective"),
        413:("F23.trans F12 = (F43.trans F54).trans F15",
             "LinearEquiv.trans F23 F12 = LinearEquiv.trans (LinearEquiv.trans F43 F54) F15")}
    old=raw.decode().splitlines(keepends=True); new=old[:]
    for e in edits:
        no=e["line"]; before=e["old_text"]; after=e["new_text"]
        a,b=substitutions[no]
        require(old[no-1]==before+"\n" and a in before and before.replace(a,b)==after and before!=after,
                "exact notation repair anchor differs")
        new[no-1]=after+"\n"
    text="".join(new)
    require(len(text.splitlines())==len(old)==494 and
            [i+1 for i,(a,b) in enumerate(zip(old,new)) if a!=b]==[e["line"] for e in edits] and
            warm.source_contract(text)==normalized_contract(raw.decode()) and
            sha(text)==cfg["expected_r3_sha256"]==ev["expected_repair_sha256"] and
            warm.blob(text.encode())==cfg["expected_r3_blob"]==ev["expected_repair_blob"],"R3 changes contract or expected bytes")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",text),
            "forbidden repaired source")
    return text.encode()


def checkpoint_r3(root,pack,group,template):
    cfg=pack["codeai_repair"]
    r2,rec2,ev2,summ2,nat2=checkpoint_r2(root,pack,group,template)
    raw=structural_fix(r2,rec2,pack)
    hraw=(root/cfg["r3_observation_path"]).read_bytes()
    sraw=(root/cfg["r3_summary_path"]).read_bytes()
    traw=(root/cfg["r3_selection_path"]).read_bytes()
    require(warm.blob(hraw)==cfg["r3_observation_blob"] and
            warm.blob(sraw)==cfg["r3_summary_blob"] and warm.blob(traw)==cfg["r3_selection_blob"],
            "R3 evidence blobs differ")
    ev=json.loads(hraw); summ=json.loads(sraw); selection=json.loads(traw)
    require(sha(sraw)==ev["summary_sha256"] and sha(traw)==ev["repair_selection_sha256"] and
            ev["summary_blob"]==cfg["r3_summary_blob"] and ev["repair_selection_blob"]==cfg["r3_selection_blob"] and
            ev["artifact_bytes_verified"] is True and ev["summary_matches_job_log"] is True and
            ev["raw_mcp_audit_matches_rows"] is True and ev["raw_mcp_audit_count"]==72 and
            selection=={"edits":{},"unresolved":[{"line":98,
              "name":"MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coordinate_transport","reason":"no admitted local trial"}]} and
            summ["internal_loop_obstruction"].endswith("('avv-r3-feedback:provider_exception:ValueError',)"),
            "R3 native repair obstruction differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==3 and summ["internal_repair_count"]==1 and
            ev["run_id"]==47301054750 and ev["job_id"]==144932502117 and ev["artifact_id"]==15825440581 and
            ev["canonical_head"]==summ["baseline_commit"]==pack["baseline_commit"] and
            ev["source_head"]==summ["head"]=="b0168be5bfdf0288b56a081790b4a8477e17e3f6","R3 history differs")
    rec=summ["records"][0]; tr=summ["internal_repair_transitions"]
    require(rec["source_head"]==ev["source_head"] and sha(raw)==rec["sha256"]==ev["source_sha256"] and
            warm.blob(raw)==rec["blob"]==ev["source_blob"]==cfg["expected_r3_blob"] and
            len(tr)==1 and tr[0]["native_status"]=="ready" and tr[0]["stage"]=="exact_capture_free_pentagon" and
            tr[0]["new_helper_sha256"]==sha(raw),"R3 candidate reconstruction differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"]; ds=cov["all_diagnostics"]; m=rec["mcp_observation"]
    require(rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and
            rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"] and
            m["success"] is True and m["partial"] is False and not m["errors"] and m["source_sha256"]==sha(raw) and
            cov["terminal"] is True and cov["partial"] is False and
            cov["observed_scope"]==[1,494] and cov["source_lines"]==cov["last_audit_line"]==494 and
            cov["accounted_declarations"]==cov["expected_declarations"]==72 and
            [row["name"] for row in cov["rows"]]==group["declarations"] and
            all(row["axioms"]==["Classical.choice","Quot.sound","propext"] for row in cov["rows"]) and
            len(ds)==ev["warning_count"]==1 and ev["error_count"]==0 and
            ds==ev["all_terminal_diagnostics"]==complete_errors(rec,raw) and ds[0]["severity"]=="warning" and
            ds[0]["line"]==87 and "omit [Fintype κ] in theorem" in ds[0]["message"] and
            [row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and
            ev["affected"]==["MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coordinate_transport"],
            "R3 terminal scope differs")
    return raw,rec,ev,summ,selection

def warning_fix_r3(raw,rec,pack):
    cfg=pack["codeai_repair"]
    require_full_failure_observation(rec)
    ev=json.loads(Path(cfg["r3_observation_path"]).read_bytes())
    require(sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"],
            "R3 warning source differs")
    ds=rec["full_source_evaluation"]["all_diagnostics"]
    require(ds==ev["all_terminal_diagnostics"] and len(ds)==1 and ds[0]["severity"]=="warning" and
            ds[0]["line"]==87 and "automatically included section variable(s) unused" in ds[0]["message"] and
            "omit [Fintype κ] in theorem" in ds[0]["message"],"exact warning scope differs")
    edit=ev["source_edit"]; old=raw.decode().splitlines(keepends=True)
    require(len(old)==494 and edit=={"insert_before_line":87,
        "old_text":"theorem p4Q2PZ37AVV_coordinate_transport [DecidableEq τIdx]",
        "insert_text":"omit [Fintype κ] in"} and old[86]==edit["old_text"]+"\n","warning anchor differs")
    new=old[:86]+[edit["insert_text"]+"\n"]+old[86:]
    text="".join(new)
    require(len(new)==495 and new[:86]+new[87:]==old and
            warm.source_contract(text)==warm.source_contract(raw.decode()) and
            sha(text)==cfg["expected_r4_sha256"]==ev["expected_repair_sha256"] and
            warm.blob(text.encode())==cfg["expected_r4_blob"]==ev["expected_repair_blob"],
            "R4 changes written contract or expected bytes")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",text),
            "forbidden repaired source")
    return text.encode()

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
        text=text.replace(mark,body.replace("\n","\n  "),1)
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

def diagnostic_helper_edit(failure):
    if failure.stage=="exact_unused_section_variable":
        raw=failure.raw; rec=failure.record
        new=warning_fix_r3(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r3_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",
            {"complete":True,"source_sha256":sha(raw),"all_diagnostics":rec["full_source_evaluation"]["all_diagnostics"],
             "affected_declarations":ev["affected"],"exact_source_edit":ev["source_edit"],
             "classification":ev["classification"],"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION",
             "result_sha256":sha(new),"old_source_replayed":False})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_unused_section_variable",
                "error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],
                "expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
    if failure.stage=="exact_capture_free_pentagon":
        raw=failure.raw; rec=failure.record
        new=structural_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r2_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",
            {"complete":True,"source_sha256":sha(raw),"all_diagnostics":rec["full_source_evaluation"]["all_diagnostics"],
             "affected_declarations":ev["affected"],"exact_source_edits":ev["exact_source_edits"],
             "classification":ev["classification"],"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION",
             "result_sha256":sha(new),"old_source_replayed":False})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_capture_free_pentagon",
                "error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],
                "expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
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

def evaluate_avv(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AVV"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        cfg=pack["codeai_repair"]
        prior=output/"R1-generator-history";prior.mkdir(exist_ok=False)
        for key,name in (("observation","generator-observation.json"),("summary","summary.json"),("native_result","native-synthesis.json")):
            (prior/name).write_bytes((root/cfg["snapshot_budget"][key+"_path"]).read_bytes())
        r2,rec2,ev2,summ2,nat2=checkpoint_r2(root,pack,group,template)
        earlier=output/"R2-complete-history";earlier.mkdir(exist_ok=False)
        for key,name in (("observation","terminal-job-observation.json"),("summary","terminal-summary.json"),("native","native-synthesis.json")):
            (earlier/name).write_bytes((root/cfg["r2_"+key+"_path"]).read_bytes())
        (earlier/"Candidate.lean").write_bytes(r2)
        seen.add(sha(r2))
        old,old_rec,history,summ,selection=checkpoint_r3(root,pack,group,template)
        previous=output/"R3-complete-history";previous.mkdir(exist_ok=False)
        for key,name in (("observation","terminal-job-observation.json"),("summary","terminal-summary.json"),("selection","repair-selection.json")):
            (previous/name).write_bytes((root/cfg["r3_"+key+"_path"]).read_bytes())
        (previous/"Candidate.lean").write_bytes(old)
        print("CODEAI_AVV_R4_R3_COMPLETE_REUSED "+json.dumps({"run":history["run_id"],"source_sha256":sha(old),
            "declarations":72,"errors":0,"warnings":1,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R0";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="exact_unused_section_variable",record=old_rec,raw=old,helper=old,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVVR4Structural")
        require(raw==warning_fix_r3(old,old_rec,pack) and warm.source_contract(raw.decode())==normalized_contract(template.decode()),
                "native warning repair differs")
        transitions.append(receipt)
        seen.add(sha(old))
        for i in range(cfg["max_internal_rounds"]):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            cid="AVVR4A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AVV"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AVV.lean").write_bytes(raw);warm.require_exact_source(green/"AVV.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AVV"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AVVRepair"+str(i+1))
            require(warm.source_contract(raw.decode())==normalized_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r4.json").read_text());group=pack["groups"][0]
    ctx=warm.snapshot(root,pack)
    require_snapshot_budget(root,pack,{k:v for k,v in ctx.items() if canonical_text(v)})
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    new=assemble(root,pack,raw).encode()
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==72,"exact declaration inventory differs")
    old,rec,history,summ,selection=checkpoint_r3(root,pack,group,raw)
    fixed=warning_fix_r3(old,rec,pack)
    require(warm.source_contract(fixed.decode())==normalized_contract(raw.decode()),"R3 normalized header differs")
    print("CODEAI_AVV_R4_HOST_REGRESSION PASS: recipe, target contract, audit inventory and partial barrier; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_avv
    raise SystemExit(warm.main())
