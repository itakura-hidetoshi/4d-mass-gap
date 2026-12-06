#!/usr/bin/env python3
"""R2: exact complete R1 observation; fixed pair expansion repair before tactic search."""
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
P2=Path("diagnostics/pz37avo/codeai-r2-fixed-pair-expansion-v1")
R1=Path("diagnostics/pz37avo/codeai-r1-right-pair-block-v1/run_codeai.py")
r1_bytes=R1.read_bytes()
assert hashlib.sha1(b"blob "+str(len(r1_bytes)).encode()+b"\0"+r1_bytes).hexdigest()=="6e1cceff168c9c635281825f25cd505efd877b8c"
r1_source=r1_bytes.decode()
r1_tail='\nif "--host-regression" in sys.argv:\n    host()\nelse:\n    warm.evaluate=evaluate_avo\n    raise SystemExit(warm.main())\n'
assert r1_source.endswith(r1_tail)
r1_source=r1_source[:-len(r1_tail)]
def r2_replace(a,b):
    global r1_source
    assert r1_source.count(a)==1,"R1 adapter anchor differs: "+a[:100]
    r1_source=r1_source.replace(a,b,1)
r2_replace("Repair is restricted to exact proof bodies; initial recipes preserve declarations","Repairs preserve mathematical declarations; an exact observed invalid local notation may be expanded before proof-body search")
r2_replace("PZ37AVO-R1-candidate","PZ37AVO-R2-candidate")
r2_replace("avo-r1-feedback","avo-r2-feedback")
r2_replace('''        template=entries[0][1]
        out=output/"initial-synthesis";out.mkdir(exist_ok=False)
        context=SimpleNamespace(stage="initial",record={"status":"UNTESTED_AUTHORED_TARGET","sha256":sha(template),"recipe_blob":cfg["recipe_blob"]},raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVOInitial")
        require(raw.decode()==assemble(root,pack,template),"native initial emission differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):''','''        old,old_rec,history=checkpoint_r1(root,pack,group,entries[0][1])
        template=source_fix(entries[0][1].decode()).encode()
        previous=output/"R1-complete-history";previous.mkdir(exist_ok=False)
        warm.write_json(previous/"terminal-job-observation.json",history)
        (previous/"Candidate.lean").write_bytes(old)
        print("CODEAI_AVO_R2_R1_COMPLETE_REUSED "+json.dumps({"run":history["run_id"],"source_sha256":sha(old),"declarations":32,"diagnostics":5,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R1";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="fixed_pair_expansion",record=old_rec,raw=old,helper=old,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVOR2FixedPairExpansion")
        require(raw.decode()==source_fix(old.decode()) and warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"native projection and notation emission differs")
        transitions.append(receipt)
        seen.add(sha(old))
        for i in range(cfg["max_internal_rounds"]):''')
r2_replace('cid="AVOR"+str(i+1)','cid="AVOR2A"+str(i+1)')
r2_replace('require(i<cfg["max_internal_rounds"] and client.calls','require(len(transitions)<cfg["max_internal_rounds"] and client.calls')
r2_replace('out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)','out=output/"internal-repair"/("R"+str(len(transitions)+1));out.mkdir(parents=True,exist_ok=False)')
r2_replace('"AVORepair"+str(i+1)','"AVOR2Repair"+str(i+1)')
r2_replace('"internal_repair_count":max(0,len(transitions)-1)','"internal_repair_count":len(transitions)')
exec(compile(r1_source,str(R1),"exec"),globals())
r1_edit=diagnostic_helper_edit
r1_host=host

OLD_NOTATION='local notation "FixCD" => (fun t : Fin (c+d+1) => Root (Ten (Leaf c l) (Leaf d m)) t.val)\n'
OLD_TERM="(FixCD v)"
NEW_TERM="(Root (Ten (Leaf c l) (Leaf d m)) v.val)"
def source_fix(text):
    require(text.count(OLD_NOTATION)==1 and text.count(OLD_TERM)==2 and NEW_TERM not in text,"observed local notation sites differ")
    new=text.replace(OLD_NOTATION,"",1).replace(OLD_TERM,NEW_TERM)
    require(new.replace(NEW_TERM,OLD_TERM).replace('local notation "Trans" =>',OLD_NOTATION+'local notation "Trans" =>',1)==text,"unintended source change")
    return new

def checkpoint_r1(root,pack,group,template):
    history=json.loads((root/P2/"R1-terminal-job-observation.json").read_text())
    rec=json.loads(history["observation_log_line"].split("CODEAI_INTERNAL_OBSERVATION ",1)[1])
    tr=json.loads(history["initial_transition_log_line"].split("CODEAI_INTERNAL_REPAIR_GENERATED ",1)[1])
    raw=assemble(root,pack,template).encode()
    require(history["source_head"]==rec["source_head"]=="08fa8681ad1365a8023f2944d8245e6e1f9818bc" and history["run_id"]==47097946730 and history["job_id"]==144225191351 and history["artifact_id"]==15716020845 and history["artifact_bytes_reobserved"] is False,"R1 history binding differs")
    require(sha(raw)==rec["sha256"]==tr["new_helper_sha256"]=="6c088dd99af76a881771e824130184693ad36320d90abcaf2e32028aff97f3b7" and warm.blob(raw)==rec["blob"]==history["source_reconstructed_blob"]=="e55c89a41aef607411b6defa8c3b73ee006c4412","R1 exact source reconstruction differs")
    require(tr["native_status"]=="ready" and tr["input_kind"]=="initial" and tr["covered_slots"]==pack["codeai_repair"]["slots"] and tr["prior_source_sha256"]==sha(template),"R1 initial native emission differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];rows=cov["rows"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["accounted_declarations"]==32 and cov["observed_scope"]==[1,277] and cov["last_audit_line"]==277 and [x["name"] for x in rows]==group["declarations"] and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False and len(cov["all_diagnostics"])==5 and len(complete_errors(rec,raw))==5,"R1 complete scope differs")
    affected=[x["name"].split("AVO_")[-1] for x in rows if x["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]
    require(affected==["insertR_cover","resolutionL","resolutionR","pathL_ident","pathR_ident","embedL","embedR","embedL_injective","embedR_injective","localOverlap","local_reconstruct","local_left_inverse","local_right_inverse","edge23_block","edge23_cross"],"R1 affected declaration inventory differs")
    return raw,rec,history

def diagnostic_helper_edit(failure):
    if failure.stage!="fixed_pair_expansion":
        return r1_edit(failure)
    rec=failure.record;raw=failure.raw
    require_full_failure_observation(rec)
    errors=complete_errors(rec,raw);cov=rec["full_source_evaluation"];rows=cov["rows"]
    text=raw.decode()
    require([d["line"] for d in errors]==[153,158,164,177,181],"exact error locations differ")
    require("Unknown identifier "+chr(96)+"t.val"+chr(96)+" at quotation precheck" in errors[0]["message"] and all("termFixCD" in d["message"] and "has not been implemented" in d["message"] for d in errors[1:3]),"exact notation diagnostic differs")
    require("rfl" in errors[3]["message"] and "p4Q2PZ37AVO_resolutionL" in errors[3]["message"] and "timeout at "+chr(96)+"whnf"+chr(96) in errors[4]["message"],"remaining path diagnostic differs")
    affected=[x["name"] for x in rows if x["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]
    new=source_fix(text)
    require(warm.blob(new.encode())==json.loads((P2/"R1-terminal-job-observation.json").read_text())["expected_repair_blob"],"R2 repair bytes differ")
    warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"source_sha256":sha(raw),"complete":True,"all_diagnostics":cov["all_diagnostics"],"affected_declarations":affected,"root_diagnostic_line":153,"expanded_use_lines":[158,164],"other_diagnostics":"pathL definitional equality and pathR timeout unresolved pending corrected full-source evaluation; no claim they are only cascades","independent_obstruction_status":"NOT_ESTABLISHED","new_blob":warm.blob(new.encode())})
    return {"old_text":text,"new_text":new,"rule":"observed_failed_binder_notation_explicit_fixed_cut","error":errors[0],"covered_slots":affected,"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}

def host_r2():
    r1_host()
    root=Path.cwd();pack=json.loads((P/"pack-r1.json").read_text());group=pack["groups"][0]
    template=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    raw,rec,history=checkpoint_r1(root,pack,group,template)
    new=source_fix(raw.decode())
    require(warm.blob(new.encode())==history["expected_repair_blob"],"exact repaired source blob differs")
    require(warm.source_contract(new)==warm.source_contract(source_fix(template.decode())),"repaired target differs")
    require(warm.source_contract(new)==warm.source_contract(raw.decode()),"public theorem contracts changed")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.|set_option\s+quotPrecheck\s+false",new),"forbidden repaired source")
    print("CODEAI_AVO_R2_HOST_REGRESSION PASS: exact R1 source and all 32 declarations; remove invalid binder notation and expand both fixed-cut uses; proof bodies unchanged; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host_r2()
else:
    warm.evaluate=evaluate_avo
    raise SystemExit(warm.main())
