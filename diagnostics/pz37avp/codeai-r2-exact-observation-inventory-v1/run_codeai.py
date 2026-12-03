#!/usr/bin/env python3
"""AVP native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37avp/codeai-r2-exact-observation-inventory-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AVP_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AVPNativeR2"/cid').replace('rec={"group":"AVL"','rec={"group":"AVP"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the fixed shared-right-pair projector sewn quotient target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve the exact AVO fixed cd Haar sectors and actual projector sewing quotient targets").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AVO/AVN/AVL/AVK definitions and actual local proof observations").replace("AVK canonical cache is independently certified","AVO canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair is restricted to exact proof bodies; initial recipes preserve declarations")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AVP-R2-candidate").replace("r9-generator-from-mcp-observation","r2-exact-observation-inventory").replace("avl-r9-generator-","avp-r2-").replace("AVL-"+'"','AVP-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AVP:actual-AVO-edge23-sewn-quotient").replace("AVL:exact-generator-diagnostic","AVP:exact-source-feedback").replace("AVK:exact-synthesis-index","AVK:exact-synthesis-kernel").replace("avl-r14-feedback","avp-r2-feedback").replace("avl-"+'"','avp-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# R1 terminal observation: 14/14 paths were read but the inherited 12-path
# bound rejected the snapshot before candidate generation. Keep all exact paths
# and all gate semantics; this is a new, bounded 14-path observation.
native=replace_one(native,'"maximum_observed_paths":12,','"maximum_observed_paths":14,')
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==14 and set(native_files)==set(pack["baseline_blobs"]), "exact R2 observation inventory differs")\n    op=obs.seal({')
src=src[:start]+native+src[end:]
exec(compile(src,str(R14),"exec"),globals())

def require_r1_observation(root,pack):
    cfg=pack["codeai_repair"]
    raw=(root/cfg["prior_observation_path"]).read_bytes()
    require(warm.blob(raw)==cfg["prior_observation_blob"],"R1 receipt changed")
    ev=json.loads(raw)
    require(ev["source_head"]=="52df46a81ae29baf495e27c9507eb01e3a043451" and
            ev["canonical_head"]==pack["baseline_commit"] and
            ev["baseline_blobs"]==pack["baseline_blobs"] and len(pack["baseline_blobs"])==14 and
            ev["target_blob"]==cfg["candidate_blob"] and ev["recipe_blob"]==cfg["recipe_blob"] and
            ev["observed_paths"]==ev["declared_paths"]==14 and ev["unavailable_paths"]==0 and
            ev["maximum_observed_paths"]==12 and ev["mcp_calls"]==ev["direct_lean_calls"]==0 and
            ev["candidate_generation_reached"] is False and ev["disposition"]=="repository_snapshot_repair_required" and
            ev["complete_baseline"] is True and ev["allow_partial_observation"] is False,
            "R1 terminal observation binding differs")

def assemble(root,pack,template):
    require_r1_observation(root,pack)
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
    if failure.stage=="initial":
        text=assemble(failure.root,failure.pack,failure.raw); error=None
        covered=failure.pack["codeai_repair"]["slots"]
    else:
        text,covered=batch(failure);error=complete_errors(failure.record,failure.raw)[0]
    return {"old_text":failure.raw.decode(),"new_text":text,"rule":"immutable_typed_recipe" if failure.stage=="initial" else "all_observed_mcp_batch","error":error,"covered_slots":covered,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}

def evaluate_avp(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AVP"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        out=output/"initial-synthesis";out.mkdir(exist_ok=False)
        context=SimpleNamespace(stage="initial",record={"status":"UNTESTED_AUTHORED_TARGET","sha256":sha(template),"recipe_blob":cfg["recipe_blob"]},raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVPR2Initial")
        require(raw.decode()==assemble(root,pack,template),"native initial emission differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            cid="AVPR2A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AVP"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AVP.lean").write_bytes(raw);warm.require_exact_source(green/"AVP.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AVP"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AVPRepair"+str(i+1))
            require(warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":max(0,len(transitions)-1),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r2.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    new=assemble(root,pack,raw).encode()
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==36,"exact declaration inventory differs")
    print("CODEAI_AVP_HOST_REGRESSION PASS: recipe, target contract, audit inventory and partial barrier; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_avp
    raise SystemExit(warm.main())
