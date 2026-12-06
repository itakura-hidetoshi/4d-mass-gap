#!/usr/bin/env python3
"""AVU native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37avu/codeai-r3-capture-free-sector-bridge-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AVU_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AVUNativeR3"/cid').replace('rec={"group":"AVL"','rec={"group":"AVU"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the fixed shared-five-edge sewn quotient common-image target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','Resume both complete R1 and R2 observations without replay; normalize the ten notation and binder capture collisions before new full-source evaluation. Preserve all statements. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve all five genuine fusion-sector decompositions and actual synthesis-kernel quotients").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AVT/AVR/AVP/AVN/AVL/AVK/AVI definitions and actual local proof observations").replace("AVK canonical cache is independently certified","AVT canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Exact terminal-bound proof elaboration changes only; preserve all statements and audit names")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AVU-R3-candidate").replace("r9-generator-from-mcp-observation","r3-capture-free-sector-bridge").replace("avl-r9-generator-","avu-r3-").replace("AVL-"+'"','AVU-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AVU:all-five-genuine-sewn-quotient-images").replace("AVL:exact-generator-diagnostic","AVU:exact-source-feedback").replace("AVK:exact-synthesis-index","AVI:exact-sector-completeness").replace("avl-r14-feedback","avu-r3-feedback").replace("avl-"+'"','avu-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the complete 16-path canonical dependency inventory.
native=replace_one(native,'"maximum_observed_paths":12,','"maximum_observed_paths":16,')
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==16 and set(native_files)==set(pack["baseline_blobs"]), "exact AVU observation inventory differs")\n    op=obs.seal({')
src=src[:start]+native+src[end:]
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


def checkpoint_r1(root,pack,group,template):
    cfg=pack["codeai_repair"]
    hraw=(root/cfg["prior_observation_path"]).read_bytes()
    sraw=(root/cfg["prior_summary_path"]).read_bytes()
    require(warm.blob(hraw)==cfg["prior_observation_blob"] and warm.blob(sraw)==cfg["prior_summary_blob"],"R1 evidence blob differs")
    ev=json.loads(hraw); summ=json.loads(sraw)
    require(sha(sraw)==ev["summary_sha256"] and ev["summary_blob"]==cfg["prior_summary_blob"] and
            ev["summary_log_artifact_equality"] is True and ev["artifact_bytes_verified"] is True,"R1 summary identity differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==1 and summ["internal_repair_count"]==0 and
            ev["run_id"]==47279963950 and ev["job_id"]==144862939838 and ev["artifact_id"]==15816210008 and
            ev["canonical_head"]==summ["baseline_commit"]==pack["baseline_commit"] and
            ev["source_head"]==summ["head"]=="d5f1cdf17c9f8baf4c841c55835d311d88a0cd1c","R1 history differs")
    rec=summ["records"][0]; raw=assemble(root,pack,template).encode()
    require(rec["source_head"]==ev["source_head"] and sha(raw)==rec["sha256"]==ev["source_sha256"] and
            warm.blob(raw)==rec["blob"]==ev["source_blob"],"R1 source reconstruction differs")
    require(len(summ["internal_repair_transitions"])==1 and
            summ["internal_repair_transitions"][0]["native_status"]=="ready" and
            summ["internal_repair_transitions"][0]["new_helper_sha256"]==sha(raw),"R1 native emission differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"]; ds=cov["all_diagnostics"]
    require(rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and
            rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"] and
            cov["terminal"] is True and cov["partial"] is False and
            cov["observed_scope"]==[1,393] and cov["source_lines"]==cov["last_audit_line"]==393 and
            cov["accounted_declarations"]==cov["expected_declarations"]==35 and
            [row["name"] for row in cov["rows"]]==group["declarations"] and
            len(ds)==16 and ds==ev["all_terminal_diagnostics"] and all(d["severity"]=="error" for d in ds) and
            [row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and len(ev["affected"])==23,
            "R1 terminal scope differs")
    return raw,rec,ev,summ

def structural_fix(raw,rec,pack):
    cfg=pack["codeai_repair"]
    require_full_failure_observation(rec)
    ev=json.loads(Path(cfg["prior_observation_path"]).read_bytes())
    require(sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"],"structural repair source differs")
    ds=rec["full_source_evaluation"]["all_diagnostics"]
    byline={d["line"]:d for d in ds}
    edits=ev["exact_source_edits"]
    require(ds==ev["all_terminal_diagnostics"] and len(byline)==16 and
            [e["line"] for e in edits]==[93,204,211,235,242,266,273,297,304,328,335] and
            "Tactic `rewrite` failed" in byline[93]["message"] and
            all("Classical.propDecidable" in byline[e["line"]]["message"] for e in edits[1:]) and
            all("change" in byline[i]["message"] for i in (223,254,285,316,347)),
            "exact terminal repair scope differs")
    old=raw.decode().splitlines(keepends=True); new=old[:]
    for e in edits:
        no=e["line"]; before=e["old_text"]; after=e["new_text"]
        require(old[no-1]==before+"\n" and before!=after,"structural repair anchor differs")
        if no==93:
            require(after=="  change (D i).mulVec (SS W x) = (D i).mulVec (SS W y) at e\n"+before,"beta repair differs")
        else:
            require("p4Q2PZ37AVU_fin_orth" in before and after.count("p4Q2PZ37AVU_fin_orth")==2 and
                    "by_cases hij : i = j" in after and "if_pos hij" in after and "if_neg hij" in after,"instance bridge differs")
        new[no-1]=after+"\n"
    text="".join(new)
    require(len(old)==393 and len(text.splitlines())==434 and
            [i+1 for i,(a,b) in enumerate(zip(old,new)) if a!=b]==[e["line"] for e in edits] and
            warm.source_contract(text)==warm.source_contract(raw.decode()) and
            sha(text)==cfg["expected_repair_sha256"]==ev["expected_repair_sha256"] and
            warm.blob(text.encode())==cfg["expected_repair_blob"]==ev["expected_repair_blob"],"repair changes statements or expected bytes")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",text),"forbidden repaired source")
    return text.encode()


def checkpoint_r2(root,pack,group,template):
    cfg=pack["codeai_repair"]
    r1,rec1,ev1,summ1=checkpoint_r1(root,pack,group,template)
    raw=structural_fix(r1,rec1,pack)
    hraw=(root/cfg["r2_observation_path"]).read_bytes()
    sraw=(root/cfg["r2_summary_path"]).read_bytes()
    require(warm.blob(hraw)==cfg["r2_observation_blob"] and warm.blob(sraw)==cfg["r2_summary_blob"],"R2 evidence blob differs")
    ev=json.loads(hraw); summ=json.loads(sraw)
    require(sha(sraw)==ev["summary_sha256"] and ev["summary_blob"]==cfg["r2_summary_blob"] and
            ev["summary_log_artifact_equality"] is True and ev["artifact_bytes_verified"] is True,"R2 summary identity differs")
    require(len(summ["records"])==1 and summ["mcp_calls"]==1 and summ["internal_repair_count"]==1 and
            ev["run_id"]==47283103173 and ev["job_id"]==144873283192 and ev["artifact_id"]==15816506355 and
            ev["canonical_head"]==summ["baseline_commit"]==pack["baseline_commit"] and
            ev["source_head"]==summ["head"]=="bfa4148544af20aa077b663e9a8c6340fd4a6537","R2 history differs")
    rec=summ["records"][0]
    require(rec["source_head"]==ev["source_head"] and sha(raw)==rec["sha256"]==ev["source_sha256"] and
            warm.blob(raw)==rec["blob"]==ev["source_blob"]==cfg["expected_repair_blob"],"R2 source reconstruction differs")
    tr=summ["internal_repair_transitions"]
    require(len(tr)==1 and tr[0]["native_status"]=="ready" and
            tr[0]["stage"]=="exact_sector_instance_structural_repair" and
            tr[0]["new_helper_sha256"]==sha(raw),"R2 native emission differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"]; ds=cov["all_diagnostics"]
    require(rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and
            rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"] and
            cov["terminal"] is True and cov["partial"] is False and
            cov["observed_scope"]==[1,434] and cov["source_lines"]==cov["last_audit_line"]==434 and
            cov["accounted_declarations"]==cov["expected_declarations"]==35 and
            [row["name"] for row in cov["rows"]]==group["declarations"] and
            len(ds)==30 and ds==ev["all_terminal_diagnostics"] and all(d["severity"]=="error" for d in ds) and
            [row["name"] for row in cov["rows"] if row["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]==ev["affected"] and len(ev["affected"])==20,
            "R2 terminal scope differs")
    return raw,rec,ev,summ

def structural_fix_r2(raw,rec,pack):
    cfg=pack["codeai_repair"]
    require_full_failure_observation(rec)
    ev=json.loads(Path(cfg["r2_observation_path"]).read_bytes())
    require(sha(raw)==ev["source_sha256"]==rec["sha256"] and warm.blob(raw)==ev["source_blob"],"R2 structural repair source differs")
    ds=rec["full_source_evaluation"]["all_diagnostics"]
    edits=ev["exact_source_edits"]
    require(ds==ev["all_terminal_diagnostics"] and len(ds)==30 and
            [e["line"] for e in edits]==[205,216,244,255,283,294,322,333,361,372] and
            all(any(d["line"]==e["line"]+3 and "unexpected token" in d["message"] for d in ds) for e in edits),
            "R2 terminal repair scope differs")
    lines=raw.decode().splitlines(keepends=True)
    for e in reversed(edits):
        no=e["line"]; before=e["old_text"]; after=e["new_text"]
        require("".join(lines[no-1:no+4])==before+"\n" and before!=after,"R2 structural repair anchor differs")
        require("intro i j" in before and "(n :=" in before and
                "intro avuI avuJ" in after and "(n :=" not in after and
                "by_cases heq : avuI = avuJ" in after and
                "if_pos heq" in after and "if_neg heq" in after and
                " a b c d q j k l m s" in after,"capture-free bridge differs")
        lines[no-1:no+4]=(after+"\n").splitlines(keepends=True)
    text="".join(lines)
    require(len(text.splitlines())==444 and
            warm.source_contract(text)==warm.source_contract(raw.decode()) and
            sha(text)==cfg["expected_r3_sha256"]==ev["expected_repair_sha256"] and
            warm.blob(text.encode())==cfg["expected_r3_blob"]==ev["expected_repair_blob"],"R3 changes statements or expected bytes")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",text),"forbidden repaired source")
    return text.encode()

def diagnostic_helper_edit(failure):
    if failure.stage=="exact_capture_free_sector_repair":
        raw=failure.raw; rec=failure.record
        new=structural_fix_r2(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["r2_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",
            {"complete":True,"source_sha256":sha(raw),"all_diagnostics":rec["full_source_evaluation"]["all_diagnostics"],
             "affected_declarations":ev["affected"],"exact_source_edits":ev["exact_source_edits"],
             "classification":ev["classification"],"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION",
             "result_sha256":sha(new),"old_source_replayed":False})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_capture_free_sector_bridge",
                "error":complete_errors(rec,raw)[0],"covered_slots":ev["affected"],
                "expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
    if failure.stage=="exact_sector_instance_structural_repair":
        raw=failure.raw; rec=failure.record
        new=structural_fix(raw,rec,failure.pack)
        ev=json.loads(Path(failure.pack["codeai_repair"]["prior_observation_path"]).read_bytes())
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",
            {"complete":True,"source_sha256":sha(raw),"all_diagnostics":rec["full_source_evaluation"]["all_diagnostics"],
             "affected_declarations":ev["affected"],"exact_source_edits":ev["exact_source_edits"],
             "classification":ev["classification"],"independent_remaining_obstructions":"UNCONFIRMED_UNTIL_NEW_FULL_SOURCE_EVALUATION",
             "result_sha256":sha(new),"old_source_replayed":False})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_beta_and_decidable_instance_repair",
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

def evaluate_avu(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AVU"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        old,old_rec,history,summ=checkpoint_r2(root,pack,group,template)
        r1,rec1,ev1,summ1=checkpoint_r1(root,pack,group,template)
        earlier=output/"R1-complete-history";earlier.mkdir(exist_ok=False)
        warm.write_json(earlier/"terminal-job-observation.json",ev1)
        warm.write_json(earlier/"terminal-summary.json",summ1)
        (earlier/"Candidate.lean").write_bytes(r1)
        seen.add(sha(r1))
        previous=output/"R2-complete-history";previous.mkdir(exist_ok=False)
        warm.write_json(previous/"terminal-job-observation.json",history)
        warm.write_json(previous/"terminal-summary.json",summ)
        (previous/"Candidate.lean").write_bytes(old)
        print("CODEAI_AVU_R3_R2_COMPLETE_REUSED "+json.dumps({"run":history["run_id"],"source_sha256":sha(old),"declarations":35,"diagnostics":30,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R1";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="exact_capture_free_sector_repair",record=old_rec,raw=old,helper=old,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVUR3Structural")
        require(raw==structural_fix_r2(old,old_rec,pack) and warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"native structural repair differs")
        transitions.append(receipt)
        seen.add(sha(old))
        for i in range(cfg["max_internal_rounds"]):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            cid="AVUR3A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AVU"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AVU.lean").write_bytes(raw);warm.require_exact_source(green/"AVU.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AVU"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(len(transitions)<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(len(transitions)+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AVUR3Repair"+str(i+1))
            require(warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r3.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    new=assemble(root,pack,raw).encode()
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==35,"exact declaration inventory differs")
    old,rec,history,summ=checkpoint_r2(root,pack,group,raw)
    fixed=structural_fix_r2(old,rec,pack)
    require(sha(fixed)==history["expected_repair_sha256"] and warm.blob(fixed)==history["expected_repair_blob"],"R3 host repair mismatch")
    print("CODEAI_AVU_R3_HOST_REGRESSION PASS: recipe, target contract, audit inventory and partial barrier; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_avu
    raise SystemExit(warm.main())
