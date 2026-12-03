#!/usr/bin/env python3
"""R15: append-only full-source repair adapter. No replay or proof promotion."""
import hashlib
import json
import difflib
from pathlib import Path
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
EVIDENCE=Path("diagnostics/pz37avl/codeai-r15-complete-feedback-v1/R14-terminal-job-observation.json")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
suffix="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(suffix)
src=src[:-len(suffix)]
def rep(a,b):
    global src
    assert src.count(a)==1,"R14 adapter anchor differs"
    src=src.replace(a,b,1)
rep('    raw=render_search_source(root,template,pack,rules,override)\n','    raw=render_search_source(root,template,pack,rules,override)\n    search_source_sha256=sha(raw)\n')
rep('"search_source_sha256":sha(scratch),"search_log_sha256":sha(log)','"search_source_sha256":search_source_sha256,"search_log_sha256":sha(log)')
rep('"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"observation_origin":chosen["rule"]["error"]["origin"],')
rep('        stage="search"\n        def search_repair(failure):','''        stage="R14_complete_feedback"
        history=json.loads((root/EVIDENCE).read_text())
        old_rec=history["record"]
        old_raw=render_search_source(root,materialized,pack,goal["rule_pool"],compact)
        validate_history(history,old_raw,group)
        warm.write_json(output/"R14-complete-reused-observation.json",history)
        (output/"R14-complete-reconstructed-source.lean.txt").write_bytes(old_raw)
        compact=apply_repair(StageFailure("search",old_rec,old_raw,None,"",compact,output))
        feedback["internal_transitions"]=list(transitions)
        print("CODEAI_R15_COMPLETE_FEEDBACK_REUSED "+json.dumps({"run":history["run_id"],"accounted":43,"old_sha256":sha(old_raw),"old_source_replayed":False},sort_keys=True),flush=True)
        stage="search"
        def search_repair(failure):''')
exec(compile(src,str(R14),"exec"),globals())
r14_edit=diagnostic_helper_edit

def validate_history(history,raw,group):
    rec=history["record"]; cov=rec["full_source_evaluation"]
    require(history["source_head"]==rec["source_head"]=="235056b6c2451b6d3a13851c7fe080e6499a6efd" and history["run_id"]==47028368839 and history["job_id"]==143986902438 and history["artifact_id"]==15683890888 and history["artifact_bytes_reobserved"] is False,"R14 lineage differs")
    require(json.loads(history["log_line"].split("CODEAI_INTERNAL_OBSERVATION ",1)[1])==rec,"R14 actual log differs")
    require(sha(raw)==rec["sha256"]=="7e01a7445043e340b5c7339de7a66b3f239c9978cb1a707675e0dcd7b48e17cd" and warm.blob(raw)==rec["blob"]=="ce1423e775f5b3aebf729014a02cafc9a7ae57ed" and len(raw.decode().splitlines())==668,"R14 exact reconstruction differs")
    require_full_failure_observation(rec)
    require(cov["terminal"] is True and cov["partial"] is False and cov["accounted_declarations"]==43 and cov["last_audit_line"]==668 and [x["name"] for x in cov["rows"]]==group["declarations"] and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False and [d["line"] for d in complete_errors(rec,raw)]==[603,607,611,620],"R14 terminal scope differs")

def diagnostic_helper_edit(failure):
    rec=failure.record
    if failure.stage=="search" and rec.get("full_source_evaluation",{}).get("complete") is True:
        require_full_failure_observation(rec)
        errors=complete_errors(rec,failure.raw)
        slots=[]
        for d in errors:
            rows=[row for row in rec["full_source_evaluation"]["rows"] if row["declaration_line"]<=d.get("line",-1)<=row["end_line"]]
            require(len(rows)==1,"HOLD: exact diagnostic declaration unavailable")
            slots.append(rows[0]["name"].split("p4Q2PZ37AVL_")[-1])
        slots=list(dict.fromkeys(slots))
        text=failure.helper.decode()
        old="  let pool : Array Name := __CODEAI_NATIVE_RULE_POOL__"
        if slots==["right_fixed","left_coordinate_injective","right_coordinate_injective","genuine_edge15"] and all("timeout at "+chr(96)+"whnf"+chr(96) in d["message"] for d in errors) and text.count(old)==1:
            A="p4Q2PZ37AVL_"; K="p4Q2PZ37AVK_"
            routes={
                "right_fixed":[A+"quot_fixed_of_support",K+"right_range",A+"supported_fixed"],
                "left_coordinate_injective":[A+"coordinate_injective_of_project",A+"global1_project",A+"total_fixed",A+"left_fixed"],
                "right_coordinate_injective":[A+"coordinate_injective_of_project",A+"global5_project",A+"total_fixed",A+"right_fixed"],
                "genuine_edge15":[A+"coordinate_transport_of_project",K+"genuine_transport",K+"genuine_left_inverse",K+"genuine_right_inverse",A+"global5_project",A+"total_fixed",A+"right_fixed"]}
            lines=["  let allPool : Array Name := __CODEAI_NATIVE_RULE_POOL__","  let preferred : Array Name :="]
            for i,(label,items) in enumerate(routes.items()):
                ns="#["+",".join(lean_name("MGAP4D.MathlibAnalytic."+n) for n in items)+"]"
                lines.append("    "+("if" if i==0 else "else if")+" label.getString == "+json.dumps(label)+" then "+ns)
            lines+=["    else allPool","  let pool := preferred.filter (fun n => allPool.contains n)"]
            return {"old_text":old,"new_text":"\n".join(lines),"rule":"observed_four_whnf_slots_typed_dependency_pool","error":errors[0],"covered_slots":slots,"expected_helper_sha256":sha(failure.helper),"observed_source_sha256":sha(failure.raw)}
    return r14_edit(failure)

def native_proof_repair(client,rec,path,raw,out):
    """Observe every error group on unchanged source before batch synthesis."""
    require_full_failure_observation(rec)
    errors=complete_errors(rec,raw)
    cov=rec["direct_full_source_evaluation"] if rec["failure_stage"]=="direct_lean" else rec["full_source_evaluation"]
    groups={}
    for d in errors:
        hits=[r for r in cov["rows"] if r["declaration_line"]<=d.get("line",-1)<=r["end_line"]]
        require(len(hits)==1,"HOLD: unassigned diagnostic")
        groups.setdefault(hits[0]["name"],[]).append(d)
    rel=str(path.relative_to(client.root))
    observations=[]
    for i,(name,ds) in enumerate(groups.items()):
        lines=sorted({choose_tactic_line(raw.decode(),d["line"]) for d in ds},key=lambda x:x or 0)
        require(lines and all(type(line) is int and line>0 for line in lines),"HOLD: missing tactic line")
        for line in lines:
            sub=out/("slot-"+str(i+1)+"-"+str(line)); sub.mkdir(parents=True,exist_ok=False)
            goal=query(client,"lean_goal",{"file_path":rel,"line":line},sub/"goal.json")
            trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,"snippets":["assumption","simp","aesop"]},sub/"trials.json")
            warm.require_exact_source(path,sha(raw))
            observations.append({"name":name,"line":line,"errors":ds,"goal":goal,"trials":trials})
    warm.write_json(out/"all-proof-repair-observations.json",observations)
    original=raw.decode().splitlines(keepends=True)
    edits=[]; patches=[]
    for item in observations:
        data={"source_sha256":sha(raw),"errors":item["errors"],"target_tactic_line":item["line"],"lean_multi_attempt":item["trials"].get("items"),"full_source_examined":True}
        rule=mcp_tactic_provider(raw.decode(),[data])
        candidate=patch_source(raw.decode(),rule)
        require(candidate!=raw.decode() and warm.source_contract(raw.decode())==warm.source_contract(candidate),"HOLD: inert or changed target")
        dest=candidate.splitlines(keepends=True)
        ops=[(a,b,c,d) for tag,a,b,c,d in difflib.SequenceMatcher(None,original,dest,autojunk=False).get_opcodes() if tag!="equal"]
        require(len(ops)==1,"HOLD: nonlocal repair")
        a,b,c,d=ops[0]; edits.append((a,b,dest[c:d])); patches.append({"name":item["name"],"line":item["line"],"patch":rule})
    edits.sort(key=lambda x:(x[0],x[1]))
    require(all(edits[i-1][1]<=edits[i][0] and edits[i-1][0]<edits[i][0] for i in range(1,len(edits))),"HOLD: overlapping batch")
    new=original[:]
    for a,b,replacement in reversed(edits): new[a:b]=replacement
    patched="".join(new).encode()
    require(patched!=raw and warm.source_contract(raw.decode())==warm.source_contract(patched.decode()),"HOLD: batch target differs")
    receipt={"patch":{"expected_sha256":sha(raw),"batch":patches},"observed_source_sha256":sha(raw),"result_sha256":sha(patched),"observation_count":len(observations),"all_observed_errors":errors,"observation_digest":sha(json.dumps(observations,sort_keys=True))}
    warm.write_json(out/"repair-transition.json",receipt)
    return patched,receipt

def host_regression():
    pack=json.loads(Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/pack-r14.json").read_text()); cfg=pack["codeai_repair"]
    mat=Path(cfg["full_evaluation_materialized_path"]).read_bytes()
    helper=(Path(cfg["candidate_path"]).parent/"compact_rule_search.lean.txt").read_bytes()
    hist=json.loads(EVIDENCE.read_text()); r13=json.loads(Path(cfg["full_evaluation_checkpoint_path"]).read_text())
    raw=render_search_source(Path.cwd(),mat,pack,r13["goal_selection"]["rule_pool"],helper)
    validate_history(hist,raw,pack["groups"][0])
    edit=diagnostic_helper_edit(StageFailure("search",hist["record"],raw,None,"",helper,None))
    require(len(edit["covered_slots"])==4,"R15 coverage differs")
    new=helper.decode().replace(edit["old_text"],edit["new_text"],1).encode()
    require(new!=helper and new.decode().count("__CODEAI_NATIVE_RULE_POOL__")==1,"R15 helper not distinct")
    changed=render_search_source(Path.cwd(),mat,pack,r13["goal_selection"]["rule_pool"],new)
    require(sha(changed)!=sha(raw) and warm.source_contract(changed.decode())==warm.source_contract(raw.decode()),"R15 target changed")
    require(helper.decode().split("partial def solve",1)[1].split("def observedRules",1)[0]==new.decode().split("partial def solve",1)[1].split("def observedRules",1)[0],"R15 solver changed")
    print("CODEAI_R15_HOST_REGRESSION PASS: complete R14 source, all four slots, distinct helper, same solver and target; not Lean certification.",flush=True)

if "--r15-host-regression" in sys.argv:
    host_regression()
else:
    warm.evaluate=evaluate
    raise SystemExit(warm.main())
