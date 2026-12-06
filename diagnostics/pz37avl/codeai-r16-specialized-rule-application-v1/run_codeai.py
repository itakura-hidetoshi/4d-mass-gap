#!/usr/bin/env python3
"""R16: replay-free complete feedback and typed rule specialization."""
import hashlib
import json
from pathlib import Path
P15=Path("diagnostics/pz37avl/codeai-r15-complete-feedback-v1/run_codeai.py")
P16=Path("diagnostics/pz37avl/codeai-r16-specialized-rule-application-v1")
R15_EVIDENCE=P16/"R15-terminal-job-observation.json"
R16_HELPER=P16/"specialize_rules.lean.txt"
r15_bytes=P15.read_bytes()
assert hashlib.sha1(b"blob "+str(len(r15_bytes)).encode()+b"\0"+r15_bytes).hexdigest()=="558febb2a6781ce148f554cd8ac27f16efea7b78"
r15_src=r15_bytes.decode()
tail='\nif "--r15-host-regression" in sys.argv:\n    host_regression()\nelse:\n    warm.evaluate=evaluate\n    raise SystemExit(warm.main())\n'
assert r15_src.endswith(tail)
r15_src=r15_src[:-len(tail)]
anchor='        compact=apply_repair(StageFailure("search",old_rec,old_raw,None,"",compact,output))'
replacement='        compact=resume_r15(root,pack,group,materialized,goal,compact,old_rec,old_raw,output,apply_repair)'
assert r15_src.count(anchor)==1
r15_src=r15_src.replace(anchor,replacement,1)
# Record compact directed-application stage observations from actual MCP,
# including failing sources, in addition to the full preserved response.
anchor='exec(compile(src,str(R14),"exec"),globals())'
replacement='''rep('            ob=require_semantics(body,raw)\\n','            for item in body["items"]:\\n                msg=item["message"]\\n                if "CODEAI_DIRECTED_STEP" in msg:\\n                    print("CODEAI_ACTUAL_MCP_DIRECTED_STEP "+json.dumps({"line":item.get("line"),"message":msg},ensure_ascii=False),flush=True)\\n            ob=require_semantics(body,raw)\\n')
exec(compile(src,str(R14),"exec"),globals())'''
assert r15_src.count(anchor)==1
r15_src=r15_src.replace(anchor,replacement,1)
exec(compile(r15_src,str(P15),"exec"),globals())
r15_edit=diagnostic_helper_edit
r15_host_regression=host_regression

def reconstruct_r15(root,pack,group,mat,goal,compact,old_rec,old_raw):
    edit=r15_edit(StageFailure("search",old_rec,old_raw,None,"",compact,None))
    require(edit["covered_slots"]==["right_fixed","left_coordinate_injective","right_coordinate_injective","genuine_edge15"],"R15 historical scope differs")
    helper=compact.decode().replace(edit["old_text"],edit["new_text"],1).encode()
    raw=render_search_source(root,mat,pack,goal["rule_pool"],helper)
    history=json.loads((root/R15_EVIDENCE).read_text())
    rec=history["record"]; tr=history["transition"]; cov=rec["full_source_evaluation"]
    require(history["source_head"]==rec["source_head"]=="8bbfb3864ba16e8067cfd53af428094e22ab3491" and history["run_id"]==47054504839 and history["job_id"]==144074496530 and history["artifact_id"]==15695420932 and history["artifact_bytes_reobserved"] is False,"R15 evidence lineage differs")
    require(json.loads(history["log_line"].split("CODEAI_INTERNAL_OBSERVATION ",1)[1])==rec and json.loads(history["transition_log_line"].split("CODEAI_INTERNAL_REPAIR_GENERATED ",1)[1])==tr,"R15 actual log differs")
    require(tr["native_status"]=="ready" and tr["prior_source_sha256"]==sha(old_raw) and tr["new_helper_sha256"]==sha(helper)=="417eee0aa20a8b4aa9c7c3c86f9124ed68548443b9a0ceba0b784314eea63039","R15 generated helper differs")
    require(sha(raw)==rec["sha256"]=="62af3cf765371fe5575ed3e9dabd757ee387db73859bf9251f9611c5c79b4789" and warm.blob(raw)==rec["blob"]=="0b68547c9acea9edb820c6f2962d7836237da0d9" and len(raw.decode().splitlines())==675,"R15 source reconstruction differs")
    require_full_failure_observation(rec)
    require(cov["terminal"] is True and cov["partial"] is False and cov["accounted_declarations"]==43 and cov["last_audit_line"]==675 and [x["name"] for x in cov["rows"]]==group["declarations"] and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False and [d["line"] for d in complete_errors(rec,raw)]==[614,618,627],"R15 full scope differs")
    require(cov["rows"][-5]["status"]==cov["rows"][-4]["status"]=="AXIOM_OBSERVED_STANDARD_ONLY","R15 fixedness evidence differs")
    return history,raw,helper

def resume_r15(root,pack,group,mat,goal,compact,old_rec,old_raw,output,apply_repair):
    history,raw,helper=reconstruct_r15(root,pack,group,mat,goal,compact,old_rec,old_raw)
    warm.write_json(output/"R15-complete-reused-observation.json",history)
    (output/"R15-complete-reconstructed-source.lean.txt").write_bytes(raw)
    print("CODEAI_R16_R15_COMPLETE_FEEDBACK_REUSED "+json.dumps({"run":history["run_id"],"accounted":43,"old_sha256":sha(raw),"old_source_replayed":False},sort_keys=True),flush=True)
    return apply_repair(StageFailure("search",history["record"],raw,None,"",helper,output))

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
        if slots==["left_coordinate_injective","right_coordinate_injective","genuine_edge15"] and all("timeout at "+chr(96)+"whnf"+chr(96) in d["message"] for d in errors) and "def avlSpecialized " not in text:
            anchor="set_option pp.fullNames true in\nset_option pp.proofs true in\n"
            solve="  let matched ← solve goal rules facts 6 #[] tr"
            require(text.count(anchor)==1 and text.count(solve)==1,"HOLD: exact helper anchors absent")
            helper=R16_HELPER.read_text()
            require(helper.count("def avlSpecialized ")==1,"R16 typed adapter differs")
            dispatch='  let matched ← if label.getString == "left_coordinate_injective" || label.getString == "right_coordinate_injective" || label.getString == "genuine_edge15" then avlSpecialized goal rules label.getString else solve goal rules facts 6 #[] tr'
            new=text.replace(anchor,helper+"\n"+anchor,1).replace(solve,dispatch,1)
            return {"old_text":text,"new_text":new,"rule":"observed_three_whnf_slots_explicit_typed_specialization","error":errors[0],"covered_slots":slots,"expected_helper_sha256":sha(failure.helper),"observed_source_sha256":sha(failure.raw)}
    return r15_edit(failure)

def r16_host_regression():
    r15_host_regression()
    pack=json.loads(Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/pack-r14.json").read_text());cfg=pack["codeai_repair"];group=pack["groups"][0]
    mat=Path(cfg["full_evaluation_materialized_path"]).read_bytes()
    compact=(Path(cfg["candidate_path"]).parent/"compact_rule_search.lean.txt").read_bytes()
    r13=json.loads(Path(cfg["full_evaluation_checkpoint_path"]).read_text());goal=r13["goal_selection"]
    old_raw=render_search_source(Path.cwd(),mat,pack,goal["rule_pool"],compact)
    old_hist=json.loads(EVIDENCE.read_text())
    validate_history(old_hist,old_raw,group)
    history,raw,helper=reconstruct_r15(Path.cwd(),pack,group,mat,goal,compact,old_hist["record"],old_raw)
    edit=diagnostic_helper_edit(StageFailure("search",history["record"],raw,None,"",helper,None))
    require(edit["covered_slots"]==["left_coordinate_injective","right_coordinate_injective","genuine_edge15"],"R16 repair inventory differs")
    new=edit["new_text"].encode()
    result=render_search_source(Path.cwd(),mat,pack,goal["rule_pool"],new)
    require(sha(result)!=sha(raw) and warm.source_contract(result.decode())==warm.source_contract(raw.decode()),"R16 target contract changed")
    require(helper.decode().split("partial def solve",1)[1].split("def observedRules",1)[0]==new.decode().split("partial def solve",1)[1].split("def observedRules",1)[0],"existing solver changed")
    print("CODEAI_R16_HOST_REGRESSION PASS: exact complete R15 source; all three diagnostics select typed specialization; unchanged solver and target; not Lean certification.",flush=True)

if "--r16-host-regression" in sys.argv:
    r16_host_regression()
else:
    warm.evaluate=evaluate
    raise SystemExit(warm.main())
