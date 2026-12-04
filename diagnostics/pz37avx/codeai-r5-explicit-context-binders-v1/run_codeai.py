#!/usr/bin/env python3
"""AVX native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37avx/codeai-r5-explicit-context-binders-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AVX_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AVXNativeR5"/cid').replace('rec={"group":"AVL"','rec={"group":"AVX"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the fixed recursive genuine sewing-context target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve typed genuine recursive sewing, AVW Haar frames and AVK coefficient-kernel quotients").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AVW/AVV/AVK/AVJ/AVI/AVH/AVE/AVC/AUM definitions and actual local proof observations").replace("AVK canonical cache is independently certified","AVW canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair is restricted to exact observed type inference and equivalent matrix identity spelling, with all other theorem statements and all earlier definitions preserved")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AVX-R5-candidate").replace("r9-generator-from-mcp-observation","r5-explicit-context-binders").replace("avl-r9-generator-","avx-r4-").replace("AVL-"+'"','AVX-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AVX:actual-recursive-context-transport").replace("AVL:exact-generator-diagnostic","AVX:exact-source-feedback").replace("AVK:exact-synthesis-index","AVW:actual-root-rotation").replace("avl-r14-feedback","avx-r5-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the complete 13-path canonical dependency inventory.
native=replace_one(native,'"maximum_observed_paths":12,','"maximum_observed_paths":13,')
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==13 and set(native_files)==set(pack["baseline_blobs"]), "exact AVX observation inventory differs")\n    op=obs.seal({')
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":len(intent_text.encode("utf-8")),')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    require(len(intent_text.encode("utf-8"))<=1048576,"HOLD_INTENT_BUDGET")\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
src=replace_one(src,'(?:def|theorem|abbrev) (p4Q2PZ37AVX_', '(?:inductive|def|theorem|abbrev) (p4Q2PZ37AVX_')
def require_snapshot_budget(root,pack,native_files):
    b=pack["codeai_repair"]["snapshot_budget"]
    require(set(native_files)==set(pack["baseline_blobs"]) and len(native_files)==b["path_count"],"snapshot paths differ")
    require(all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),"snapshot blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"] and 0<size<=1048576,"snapshot budget differs")
    print("CODEAI_AVX_EXACT_SNAPSHOT_BYTES",size,flush=True)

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

def checkpoint(root,pack,group,template):
    cfg=pack["codeai_repair"]
    old=(root/cfg["r1_source_path"]).read_bytes()
    sr=(root/cfg["r1_summary_path"]).read_bytes()
    er=(root/cfg["r1_observation_path"]).read_bytes()
    require(warm.blob(old)==cfg["r1_source_blob"] and warm.blob(sr)==cfg["r1_summary_blob"] and warm.blob(er)==cfg["r1_observation_blob"],"R1 saved blobs differ")
    summ=json.loads(sr); ev=json.loads(er); rec=summ["records"][0]
    require(sha(sr)==ev["summary_sha256"] and sha(old)==ev["source_sha256"]==rec["sha256"] and warm.blob(old)==ev["source_blob"]==rec["blob"],"R1 source/summary hashes differ")
    require(ev["artifact_bytes_verified"] is True and ev["summary_matches_job_log"] is True and ev["raw_mcp_audit_matches_rows"] is True and ev["raw_mcp_diagnostics_match_rows"] is True and ev["raw_mcp_audit_count"]==19,"R1 evidence differs")
    require(ev["run_id"]==47318125920 and ev["job_id"]==144990400656 and ev["artifact_id"]==15830984902 and summ["head"]==ev["source_head"]=="2f1a480e169afe18652b75fabc9bc0caa2644a48" and summ["baseline_commit"]==pack["baseline_commit"]==ev["canonical_head"],"R1 provenance differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==1 and summ["internal_repair_count"]==0 and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R1 execution gate differs")
    require(assemble(root,pack,template).encode()==old,"R1 source reconstruction differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];ds=cov["all_diagnostics"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,259] and cov["last_audit_line"]==259 and cov["accounted_declarations"]==cov["expected_declarations"]==26 and [row["name"] for row in cov["rows"]]==group["declarations"],"R1 complete coverage differs")
    require(ds==ev["all_terminal_diagnostics"]==complete_errors(rec,old) and len(ds)==67 and all(x["severity"]=="error" for x in ds),"R1 diagnostics differ")
    require([row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and len(ev["affected"])==21 and sum(row["axioms"] is not None for row in cov["rows"])==19,"R1 audit coverage differs")
    tr=summ["internal_repair_transitions"]
    require(len(tr)==1 and tr[0]["native_status"]=="ready" and tr[0]["new_helper_sha256"]==sha(old),"R1 native emission differs")
    return old,rec,ev

def structural_fix(raw,rec,pack):
    cfg=pack["codeai_repair"];ev=json.loads(Path(cfg["r1_observation_path"]).read_bytes())
    require_full_failure_observation(rec)
    require(sha(raw)==rec["sha256"]==ev["source_sha256"] and warm.blob(raw)==ev["source_blob"] and rec["full_source_evaluation"]["all_diagnostics"]==ev["all_terminal_diagnostics"],"exact repair binding differs")
    ds=ev["all_terminal_diagnostics"]
    require(all(any(x["line"]==i and "unsolved goals" in x["message"] for x in ds) for i in (38,46,58,66)) and any(x["line"]==141 and "motive is not type correct" in x["message"] for x in ds) and all(any(x["line"]==i and "OfNat" in x["message"] for x in ds) for i in (163,167)) and all(any(x["line"]==i and "Failed to infer type of definition" in x["message"] for x in ds) for i in (172,175)),"R1 root diagnoses differ")
    lines=raw.decode().splitlines(keepends=True);edits=ev["exact_source_edits"]
    require([e["line"] for e in edits]==[40,48,60,68,141,152,173,176,197],"repair inventory differs")
    for e in edits:
        i=e["line"];old=e["old_text"];new=e["new_text"]
        require(lines[i-1]==old+"\n" and new!=old,"repair anchor differs")
        if i in (40,48,60,68):
            require(new==old+"\n        rfl","submatrix distribution repair differs")
        elif i==141:
            require(new=="  have hf : JH n q s A * U=U := by\n    calc\n      _ = (U*U.transpose)*U :=\n        congrArg (fun P : AvxMat (n+q) (n+q) => P*U) hp.symm\n      _ = _ := by rw [Matrix.mul_assoc,hg,Matrix.mul_one]","dependent rewrite repair differs")
        elif i==152:
            require(new==old+"\nattribute [local instance 10] Classical.decEq","local equality inference repair differs")
        else:
            require(new==old.replace("(fun e =>","(n := a+q) (N := n+p) (fun e : η =>",1),"explicit degree/index repair differs")
        lines[i-1]=new+"\n"
    result="".join(lines)
    require(len(result.splitlines())==268 and warm.source_contract(result)==warm.source_contract(raw.decode()) and sha(result)==cfg["expected_r2_sha256"]==ev["expected_repair_sha256"] and warm.blob(result.encode())==cfg["expected_r2_blob"]==ev["expected_repair_blob"],"exact repaired bytes or contract differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",result),"forbidden repaired source")
    return result.encode()

def normalize_frame_contract(text):
    text=text.replace(" =\n      @Matrix.diagonal (IR × η) ℝ (Classical.decEq _) _ (fun _ => 1) := by","=1 := by")
    text=text.replace(" =\n      @Matrix.diagonal (IL × η) ℝ (Classical.decEq _) _ (fun _ => 1) := by","=1 := by")
    return warm.source_contract(text)

def checkpoint_r2(root,pack,group,template):
    cfg=pack["codeai_repair"]
    r1,r1rec,r1ev=checkpoint(root,pack,group,template)
    raw=structural_fix(r1,r1rec,pack)
    sr=(root/cfg["r2_summary_path"]).read_bytes()
    er=(root/cfg["r2_observation_path"]).read_bytes()
    require(warm.blob(sr)==cfg["r2_summary_blob"] and warm.blob(er)==cfg["r2_observation_blob"],"R2 evidence blobs differ")
    summ=json.loads(sr);ev=json.loads(er);rec=summ["records"][0]
    require(sha(sr)==ev["summary_sha256"] and sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"]==rec["blob"]==cfg["expected_r2_blob"],"R2 source/summary hashes differ")
    require(ev["artifact_bytes_verified"] is True and ev["summary_matches_job_log"] is True and ev["raw_mcp_audit_matches_rows"] is True and ev["raw_mcp_diagnostics_match_rows"] is True and ev["raw_mcp_audit_count"]==16,"R2 evidence differs")
    require(ev["run_id"]==47320423394 and ev["job_id"]==144998278394 and ev["artifact_id"]==15833186902 and summ["head"]==ev["source_head"]=="248110ce820f8f605834c753b086fca3fe3fa0b5" and summ["baseline_commit"]==pack["baseline_commit"]==ev["canonical_head"],"R2 provenance differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==1 and summ["internal_repair_count"]==1 and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R2 execution gate differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];ds=cov["all_diagnostics"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,268] and cov["last_audit_line"]==268 and cov["accounted_declarations"]==cov["expected_declarations"]==26 and [row["name"] for row in cov["rows"]]==group["declarations"],"R2 complete coverage differs")
    require(ds==ev["all_terminal_diagnostics"] and len(ds)==31 and sum(x["severity"]=="error" for x in ds)==29 and sum(x["severity"]=="warning" for x in ds)==2 and complete_errors(rec,raw)==[x for x in ds if x["severity"]=="error"],"R2 diagnostics differ")
    require([row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and len(ev["affected"])==14 and sum(row["axioms"] is not None for row in cov["rows"])==16,"R2 audit coverage differs")
    tr=summ["internal_repair_transitions"]
    require(len(tr)==1 and tr[0]["native_status"]=="ready" and tr[0]["new_helper_sha256"]==sha(raw) and tr[0]["prior_source_sha256"]==sha(r1),"R2 native emission differs")
    return raw,rec,ev

def frame_index_fix(raw,rec,pack):
    cfg=pack["codeai_repair"];ev=json.loads(Path(cfg["r2_observation_path"]).read_bytes())
    require_full_failure_observation(rec)
    require(sha(raw)==rec["sha256"]==ev["source_sha256"] and warm.blob(raw)==ev["source_blob"] and rec["full_source_evaluation"]["all_diagnostics"]==ev["all_terminal_diagnostics"],"R2 repair binding differs")
    ds=ev["all_terminal_diagnostics"]
    require(all(any(x["line"]==i and "OfNat" in x["message"] for x in ds) for i in (172,176)) and all(any(x["line"]==i and x["severity"]=="warning" for x in ds) for i in (181,184)) and all(any(x["line"]==i and "Function expected" in x["message"] for x in ds) for i in (192,199)),"R2 root diagnoses differ")
    lines=raw.decode().split("\n");old_prefix=lines[:166];old_suffix=lines[228:]
    hunks=ev["exact_source_hunks"]
    require([x["start"] for x in hunks]==[167,168,172,176,179,181,184,187,193,200,206,210,218,224,227],"exact R3 repair scope differs")
    for h in reversed(hunks):
        i=h["start"]-1;before=h["old_lines"];after=h["new_lines"]
        require(lines[i:i+len(before)]==before and before!=after and i>=166 and i+len(before)<=228,"R3 exact edit anchor differs")
        lines[i:i+len(before)]=after
    result="\n".join(lines)
    require(lines[:166]==old_prefix and lines[-len(old_suffix):]==old_suffix,"R3 altered preserved scope")
    require(len(result.splitlines())==308 and normalize_frame_contract(result)==warm.source_contract(raw.decode()),"R3 source contract differs")
    require(sha(result)==cfg["expected_r3_sha256"]==ev["expected_repair_sha256"] and warm.blob(result.encode())==cfg["expected_r3_blob"]==ev["expected_repair_blob"],"R3 candidate bytes differ")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",result),"forbidden repaired source")
    return result.encode()

def checkpoint_r3(root,pack,group,template):
    cfg=pack["codeai_repair"]
    r2,r2rec,r2ev=checkpoint_r2(root,pack,group,template)
    raw=frame_index_fix(r2,r2rec,pack)
    sr=(root/cfg["r3_summary_path"]).read_bytes()
    er=(root/cfg["r3_observation_path"]).read_bytes()
    require(warm.blob(sr)==cfg["r3_summary_blob"] and warm.blob(er)==cfg["r3_observation_blob"],"R3 evidence blobs differ")
    summ=json.loads(sr);ev=json.loads(er);rec=summ["records"][0]
    require(sha(sr)==ev["summary_sha256"] and sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"]==rec["blob"]==cfg["expected_r3_blob"],"R3 source/summary hashes differ")
    require(ev["artifact_bytes_verified"] is True and ev["summary_matches_job_log"] is True and ev["raw_mcp_audit_matches_rows"] is True and ev["raw_mcp_diagnostics_match_rows"] is True and ev["raw_mcp_audit_count"]==17,"R3 evidence differs")
    require(ev["run_id"]==47326301278 and ev["job_id"]==145018294519 and ev["artifact_id"]==15836469134 and summ["head"]==ev["source_head"]=="2dcc5e94585eb59f2d32420c156108b7f45da4b7" and summ["baseline_commit"]==pack["baseline_commit"]==ev["canonical_head"],"R3 provenance differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==1 and summ["internal_repair_count"]==1 and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R3 execution gate differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];ds=cov["all_diagnostics"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,308] and cov["last_audit_line"]==308 and cov["accounted_declarations"]==cov["expected_declarations"]==26 and [row["name"] for row in cov["rows"]]==group["declarations"],"R3 complete coverage differs")
    require(ds==ev["all_terminal_diagnostics"]==complete_errors(rec,raw) and len(ds)==169 and all(x["severity"]=="error" for x in ds),"R3 diagnostics differ")
    require([row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and len(ev["affected"])==16 and sum(row["axioms"] is not None for row in cov["rows"])==17,"R3 audit coverage differs")
    tr=summ["internal_repair_transitions"]
    require(len(tr)==1 and tr[0]["native_status"]=="ready" and tr[0]["new_helper_sha256"]==sha(raw) and tr[0]["prior_source_sha256"]==sha(r2),"R3 native emission differs")
    return raw,rec,ev

def qualified_projection_fix(raw,rec,pack):
    cfg=pack["codeai_repair"];ev=json.loads(Path(cfg["r3_observation_path"]).read_bytes())
    require_full_failure_observation(rec)
    require(sha(raw)==rec["sha256"]==ev["source_sha256"] and warm.blob(raw)==ev["source_blob"] and rec["full_source_evaluation"]["all_diagnostics"]==ev["all_terminal_diagnostics"],"R3 repair binding differs")
    ds=ev["all_terminal_diagnostics"]
    require(all(any(x["line"]==i and "Lean.Parser.Term.proj" in x["message"] and "quot_precheck" in x["message"] for x in ds) for i in (169,171)),"R3 root diagnoses differ")
    lines=raw.decode().splitlines(keepends=True);edits=ev["exact_source_edits"]
    require([e["line"] for e in edits]==[169,171],"R4 repair inventory differs")
    for e in edits:
        i=e["line"];old=e["old_text"];new=e["new_text"]
        side="left" if i==169 else "right"
        before=f"(p4Q2PZ37AVW_{side}Haar L M R q s).F i"
        after=f"p4Q2PZ37AVI_Resolution.F (p4Q2PZ37AVW_{side}Haar L M R q s) i"
        require(lines[i-1]==old+"\n" and old.count(before)==1 and new==old.replace(before,after) and new!=old,"qualified projection anchor differs")
        lines[i-1]=new+"\n"
    result="".join(lines)
    require(len(result.splitlines())==308 and warm.source_contract(result)==warm.source_contract(raw.decode()),"R4 source contract differs")
    require(sha(result)==cfg["expected_r4_sha256"]==ev["expected_repair_sha256"] and warm.blob(result.encode())==cfg["expected_r4_blob"]==ev["expected_repair_blob"],"R4 exact source differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",result),"forbidden repaired source")
    return result.encode()


def checkpoint_r4(root,pack,group,old,old_rec):
    cfg=pack["codeai_repair"]
    raw=qualified_projection_fix(old,old_rec,pack)
    saved=(root/cfg["r4_source_path"]).read_bytes()
    sr=(root/cfg["r4_summary_path"]).read_bytes()
    er=(root/cfg["r4_observation_path"]).read_bytes()
    require(raw==saved and warm.blob(raw)==cfg["r4_source_blob"] and warm.blob(sr)==cfg["r4_summary_blob"] and warm.blob(er)==cfg["r4_observation_blob"],"R4 evidence blobs differ")
    summ=json.loads(sr);ev=json.loads(er);rec=summ["records"][0]
    require(sha(sr)==ev["summary_sha256"] and sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"]==rec["blob"]==cfg["expected_r4_blob"],"R4 source/summary hashes differ")
    require(ev["artifact_bytes_verified"] is True and ev["summary_matches_job_log"] is True and ev["raw_mcp_audit_matches_rows"] is True and ev["raw_mcp_diagnostics_match_rows"] is True and ev["raw_mcp_audit_count"]==26,"R4 evidence differs")
    require(ev["run_id"]==47327817223 and ev["job_id"]==145023494262 and ev["artifact_id"]==15838760558 and summ["head"]==ev["source_head"]=="5a39231bfa0e3fb77ed59b7b61bcd3fd26919661" and summ["baseline_commit"]==pack["baseline_commit"]==ev["canonical_head"],"R4 provenance differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==1 and summ["internal_repair_count"]==1 and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R4 execution gate differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];ds=cov["all_diagnostics"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,308] and cov["last_audit_line"]==308 and cov["accounted_declarations"]==cov["expected_declarations"]==26 and [row["name"] for row in cov["rows"]]==group["declarations"],"R4 complete coverage differs")
    require(ds==ev["all_terminal_diagnostics"] and len(ds)==16 and sum(x["severity"]=="error" for x in ds)==15 and sum(x["severity"]=="warning" for x in ds)==1 and complete_errors(rec,raw)==[x for x in ds if x["severity"]=="error"],"R4 diagnostics differ")
    require([row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and len(ev["affected"])==10 and all(row["axioms"] is not None for row in cov["rows"]),"R4 audit coverage differs")
    require(all(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"][:16]) and all("sorryAx" in row["axioms"] for row in cov["rows"][16:]),"R4 observed boundary differs")
    tr=summ["internal_repair_transitions"]
    require(len(tr)==1 and tr[0]["native_status"]=="ready" and tr[0]["new_helper_sha256"]==sha(raw) and tr[0]["prior_source_sha256"]==sha(old),"R4 native emission differs")
    return raw,rec,ev

SL_EXACT="(p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C)"
SR_EXACT="(p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C)"
C_BINDER="(C : η → Ctx a q n p) "

def normalize_context_contract(text):
    # Only syntactic expansion of the exact previous local notations and
    # explicit binding of the same context family are normalized.
    text=text.replace(SL_EXACT,"SL").replace(SR_EXACT,"SR")
    text=re.sub(r"(?m)^((?:theorem|def) p4Q2PZ37AVX_\w+ )"+re.escape(C_BINDER),r"\1",text)
    return normalize_frame_contract(text)

def explicit_context_fix(raw,rec,pack):
    cfg=pack["codeai_repair"];ev=json.loads(Path(cfg["r4_observation_path"]).read_bytes())
    require_full_failure_observation(rec)
    require(sha(raw)==rec["sha256"]==ev["source_sha256"] and warm.blob(raw)==ev["source_blob"] and rec["full_source_evaluation"]["all_diagnostics"]==ev["all_terminal_diagnostics"],"R4 repair binding differs")
    ds=ev["all_terminal_diagnostics"]
    require(all(any(x["line"]==i and "Unknown identifier `C`" in x["message"] for x in ds) for i in (212,219,225)),"R4 root diagnostics differ")
    lines=raw.decode().splitlines(keepends=True)
    require(lines[203]=="variable (C : η → Ctx a q n p)\n" and lines[205]=='local notation "SL" => '+SL_EXACT+"\n" and lines[206]=='local notation "SR" => '+SR_EXACT+"\n","R4 notation anchors differ")
    old=lines[:]
    for i in (203,205,206):
        lines[i]="\n"
    for i in range(209,278):
        lines[i]=re.sub(r"^((?:theorem|def) p4Q2PZ37AVX_\w+ )",lambda m:m[1]+C_BINDER,lines[i])
        lines[i]=re.sub(r"\bS[LR]\b",lambda m:SL_EXACT if m[0]=="SL" else SR_EXACT,lines[i])
    edits=[{"line":i+1,"old_text":a.rstrip("\n"),"new_text":b.rstrip("\n")} for i,(a,b) in enumerate(zip(old,lines)) if a!=b]
    require(edits==ev["exact_source_edits"] and len(edits)==29,"R5 exact edit inventory differs")
    result="".join(lines)
    require(lines[:203]==old[:203] and lines[278:]==old[278:] and len(result.splitlines())==308,"R5 preserved scope differs")
    require(normalize_context_contract(result)==normalize_frame_contract(raw.decode()),"R5 normalized contract differs")
    require(sha(result)==cfg["expected_r5_sha256"]==ev["expected_repair_sha256"] and warm.blob(result.encode())==cfg["expected_r5_blob"]==ev["expected_repair_blob"],"R5 exact source differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",result),"forbidden repaired source")
    return result.encode()

def diagnostic_helper_edit(failure):
    if failure.stage=="explicit_context_binders":
        raw=failure.raw;rec=failure.record
        new=explicit_context_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r4_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"source_sha256":sha(raw),"all_diagnostics":ev["all_terminal_diagnostics"],"affected_declarations":ev["affected"],"classification":ev["classification"],"exact_source_edits":ev["exact_source_edits"],"result_sha256":sha(new),"old_source_replayed":False,"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION"})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_explicit_context_binders","error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}

    if failure.stage=="exact_qualified_projection":
        raw=failure.raw;rec=failure.record
        new=qualified_projection_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r3_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"source_sha256":sha(raw),"all_diagnostics":ev["all_terminal_diagnostics"],"affected_declarations":ev["affected"],"classification":ev["classification"],"exact_source_edits":ev["exact_source_edits"],"result_sha256":sha(new),"old_source_replayed":False,"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION"})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_qualified_projection","error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}

    if failure.stage=="exact_frame_index":
        raw=failure.raw;rec=failure.record
        new=frame_index_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r2_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"source_sha256":sha(raw),"all_diagnostics":ev["all_terminal_diagnostics"],"affected_declarations":ev["affected"],"classification":ev["classification"],"exact_source_hunks":ev["exact_source_hunks"],"result_sha256":sha(new),"old_source_replayed":False,"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION"})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_frame_index","error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}

    if failure.stage=="exact_typed_context":
        raw=failure.raw;rec=failure.record
        new=structural_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r1_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"source_sha256":sha(raw),"all_diagnostics":ev["all_terminal_diagnostics"],"affected_declarations":ev["affected"],"classification":ev["classification"],"exact_source_edits":ev["exact_source_edits"],"result_sha256":sha(new),"old_source_replayed":False,"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION"})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_typed_context","error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}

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

def evaluate_avx(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AVX"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        r1,r1rec,r1ev=checkpoint(root,pack,group,template)
        r2,r2rec,r2ev=checkpoint_r2(root,pack,group,template)
        old,old_rec,ev=checkpoint_r3(root,pack,group,template)
        prior=output/"R1-complete-history";prior.mkdir(exist_ok=False)
        for key,name in (("source","Candidate.lean"),("summary","summary.json"),("observation","terminal-observation.json")):
            (prior/name).write_bytes((root/cfg["r1_"+key+"_path"]).read_bytes())
        require((prior/"Candidate.lean").read_bytes()==r1,"R1 history differs")
        prior2=output/"R2-complete-history";prior2.mkdir(exist_ok=False)
        (prior2/"Candidate.lean").write_bytes(r2)
        for key,name in (("summary","summary.json"),("observation","terminal-observation.json")):
            (prior2/name).write_bytes((root/cfg["r2_"+key+"_path"]).read_bytes())
        prior3=output/"R3-complete-history";prior3.mkdir(exist_ok=False)
        (prior3/"Candidate.lean").write_bytes(old)
        for key,name in (("summary","summary.json"),("observation","terminal-observation.json")):
            (prior3/name).write_bytes((root/cfg["r3_"+key+"_path"]).read_bytes())
        print("CODEAI_AVX_R4_R1_R2_R3_COMPLETE_REUSED "+json.dumps({"r1_run":r1ev["run_id"],"r2_run":r2ev["run_id"],"r3_run":ev["run_id"],"source_sha256":sha(old),"declarations":26,"errors":169,"warnings":0,"old_source_replayed":False},sort_keys=True),flush=True)
        r4,r4rec,r4ev=checkpoint_r4(root,pack,group,old,old_rec)
        prior4=output/"R4-complete-history";prior4.mkdir(exist_ok=False)
        for key,name in (("source","Candidate.lean"),("summary","summary.json"),("observation","terminal-observation.json")):
            (prior4/name).write_bytes((root/cfg["r4_"+key+"_path"]).read_bytes())
        require((prior4/"Candidate.lean").read_bytes()==r4,"R4 history differs")
        print("CODEAI_AVX_R5_R1_R2_R3_R4_COMPLETE_REUSED "+json.dumps({"r4_run":r4ev["run_id"],"source_sha256":sha(r4),"declarations":26,"errors":15,"warnings":1,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R0";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="explicit_context_binders",record=r4rec,raw=r4,helper=r4,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVXR5ExplicitContext")
        require(raw==explicit_context_fix(r4,r4rec,pack),"native repair differs")
        transitions.append(receipt)
        seen.add(sha(r1));seen.add(sha(r2));seen.add(sha(old));seen.add(sha(r4))
        for i in range(cfg["max_internal_rounds"]):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            cid="AVXR5A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AVX"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AVX.lean").write_bytes(raw);warm.require_exact_source(green/"AVX.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AVX"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AVXRepair"+str(i+1))
            require(normalize_context_contract(raw.decode())==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r5.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    new=assemble(root,pack,raw).encode()
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==26,"exact declaration inventory differs")
    old,rec,ev=checkpoint(root,pack,group,raw)
    fixed=structural_fix(old,rec,pack)
    require(warm.source_contract(fixed.decode())==warm.source_contract(raw.decode()),"R2 contract differs")
    old2,rec2,ev2=checkpoint_r2(root,pack,group,raw)
    fixed3=frame_index_fix(old2,rec2,pack)
    require(normalize_frame_contract(fixed3.decode())==warm.source_contract(raw.decode()),"R3 normalized contract differs")
    old3,rec3,ev3=checkpoint_r3(root,pack,group,raw)
    fixed4=qualified_projection_fix(old3,rec3,pack)
    require(normalize_frame_contract(fixed4.decode())==warm.source_contract(raw.decode()),"R4 normalized contract differs")
    old4,rec4,ev4=checkpoint_r4(root,pack,group,old3,rec3)
    fixed5=explicit_context_fix(old4,rec4,pack)
    require(normalize_context_contract(fixed5.decode())==warm.source_contract(raw.decode()),"R5 normalized contract differs")
    print("CODEAI_AVX_R5_HOST_REGRESSION PASS: recipe, target contract, audit inventory and partial barrier; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_avx
    raise SystemExit(warm.main())
