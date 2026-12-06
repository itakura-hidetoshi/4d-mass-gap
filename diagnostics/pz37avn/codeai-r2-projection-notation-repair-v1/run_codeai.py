#!/usr/bin/env python3
"""R2: exact complete R1 observation; projection and notation repair before tactic search."""
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
P2=Path("diagnostics/pz37avn/codeai-r2-projection-notation-repair-v1")
R1=Path("diagnostics/pz37avn/codeai-r1-pair-projector-sewing-v1/run_codeai.py")
r1_bytes=R1.read_bytes()
assert hashlib.sha1(b"blob "+str(len(r1_bytes)).encode()+b"\0"+r1_bytes).hexdigest()=="163b663f90c46c5b5b9fbbe62ba92233e74d2424"
r1_source=r1_bytes.decode()
r1_tail='\nif "--host-regression" in sys.argv:\n    host()\nelse:\n    warm.evaluate=evaluate_avn\n    raise SystemExit(warm.main())\n'
assert r1_source.endswith(r1_tail)
r1_source=r1_source[:-len(r1_tail)]
def r2_replace(a,b):
    global r1_source
    assert r1_source.count(a)==1,"R1 adapter anchor differs: "+a[:100]
    r1_source=r1_source.replace(a,b,1)
r2_replace("Repair is restricted to exact proof bodies; initial recipes preserve declarations","Repairs preserve mathematical declarations; an exact observed field spelling or definition unfolding may be repaired before proof-body search")
r2_replace("PZ37AVN-R1-candidate","PZ37AVN-R2-candidate")
r2_replace("avn-r1-feedback","avn-r2-feedback")
r2_replace('''        template=entries[0][1]
        out=output/"initial-synthesis";out.mkdir(exist_ok=False)
        context=SimpleNamespace(stage="initial",record={"status":"UNTESTED_AUTHORED_TARGET","sha256":sha(template),"recipe_blob":cfg["recipe_blob"]},raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVNInitial")
        require(raw.decode()==assemble(root,pack,template),"native initial emission differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):''','''        old,old_rec,history=checkpoint_r1(root,pack,group,entries[0][1])
        template=notation_fix(entries[0][1].decode()).encode()
        previous=output/"R1-complete-history";previous.mkdir(exist_ok=False)
        warm.write_json(previous/"terminal-job-observation.json",history)
        (previous/"Candidate.lean").write_bytes(old)
        print("CODEAI_AVN_R2_R1_COMPLETE_REUSED "+json.dumps({"run":history["run_id"],"source_sha256":sha(old),"declarations":28,"diagnostics":5,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R1";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="projection_notation",record=old_rec,raw=old,helper=old,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVNR2ProjectionNotation")
        require(raw.decode()==source_fix(old.decode()) and warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"native projection and notation emission differs")
        transitions.append(receipt)
        seen.add(sha(old))
        for i in range(cfg["max_internal_rounds"]):''')
r2_replace('cid="AVNR"+str(i+1)','cid="AVNR2A"+str(i+1)')
r2_replace('require(i<cfg["max_internal_rounds"] and client.calls','require(len(transitions)<cfg["max_internal_rounds"] and client.calls')
r2_replace('out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)','out=output/"internal-repair"/("R"+str(len(transitions)+1));out.mkdir(parents=True,exist_ok=False)')
r2_replace('"AVNRepair"+str(i+1)','"AVNR2Repair"+str(i+1)')
r2_replace('"internal_repair_count":max(0,len(transitions)-1)','"internal_repair_count":len(transitions)')
exec(compile(r1_source,str(R1),"exec"),globals())
r1_edit=diagnostic_helper_edit
r1_host=host

OLD_SPAN="  unfold p4Q2PZ37AVN_contextMatrix p4Q2PZ37AVH_project\n    p4Q2PZ37AVM_sectorProject\n  rw [← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul,one_mul,\n    p4Q2PZ37AVN_lift_total]\n"
NEW_SPAN="  unfold p4Q2PZ37AVN_contextMatrix p4Q2PZ37AVM_sectorProject\n    p4Q2PZ37AVH_project\n  rw [← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul,one_mul,\n    p4Q2PZ37AVN_lift_total]\n"
def notation_fix(text):
    require(text.count('Tot.mulVec') in (1,3),"field occurrence inventory differs")
    require('(Tot).mulVec' not in text,"unexpected notation state")
    new=text.replace("Tot.mulVec","(Tot).mulVec")
    require(new.replace("(Tot).mulVec","Tot.mulVec")==text,"notation repair changed nonlocal bytes")
    return new

def source_fix(text):
    require(text.count(OLD_SPAN)==1 and text.count("Tot.mulVec")==3,"observed repair sites differ")
    new=notation_fix(text.replace(OLD_SPAN,NEW_SPAN,1))
    require(new.replace(NEW_SPAN,OLD_SPAN,1).replace("(Tot).mulVec","Tot.mulVec")==text,"unintended source change")
    return new

def checkpoint_r1(root,pack,group,template):
    history=json.loads((root/P2/"R1-terminal-job-observation.json").read_text())
    rec=json.loads(history["observation_log_line"].split("CODEAI_INTERNAL_OBSERVATION ",1)[1])
    tr=json.loads(history["initial_transition_log_line"].split("CODEAI_INTERNAL_REPAIR_GENERATED ",1)[1])
    raw=assemble(root,pack,template).encode()
    require(history["source_head"]==rec["source_head"]=="b8f3d12a8bb4fe2f0ca4e2692292a54abc3dfdb9" and history["run_id"]==47089103284 and history["job_id"]==144193099503 and history["artifact_id"]==15709454349 and history["artifact_bytes_reobserved"] is False,"R1 history binding differs")
    require(sha(raw)==rec["sha256"]==tr["new_helper_sha256"]=="933ab3e1c8f75913f791e543ddcb2c35e44a746670bd19936a703ff0d7c24bfb" and warm.blob(raw)==rec["blob"]==history["source_reconstructed_blob"]=="5333d55b505b929c8cfe7cc41e009781b426e54b","R1 exact source reconstruction differs")
    require(tr["native_status"]=="ready" and tr["input_kind"]=="initial" and tr["covered_slots"]==pack["codeai_repair"]["slots"] and tr["prior_source_sha256"]==sha(template),"R1 initial native emission differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];rows=cov["rows"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["accounted_declarations"]==28 and cov["observed_scope"]==[1,264] and cov["last_audit_line"]==264 and [x["name"] for x in rows]==group["declarations"] and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False and len(cov["all_diagnostics"])==5 and len(complete_errors(rec,raw))==4,"R1 complete scope differs")
    affected=[x["name"].split("AVN_")[-1] for x in rows if x["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]
    require(affected==["context_project","left_range","right_range","left_fixed","right_fixed","right_total_fixed","local_left_injective","local_right_injective","edge12_local","edge12_global"],"R1 affected declaration inventory differs")
    return raw,rec,history

def diagnostic_helper_edit(failure):
    if failure.stage!="projection_notation":
        return r1_edit(failure)
    rec=failure.record;raw=failure.raw
    require_full_failure_observation(rec)
    errors=complete_errors(rec,raw);cov=rec["full_source_evaluation"];rows=cov["rows"]
    text=raw.decode()
    proj=[d for d in errors if d["message"].startswith("unsolved goals")]
    fields=[d for d in errors if d["message"]=="Unknown identifier "+chr(96)+"«Tot».mulVec"+chr(96)]
    require(len(proj)==1 and len(fields)==3 and "⊢ K " in proj[0]["message"] and " =\n    J " in proj[0]["message"] and "p4Q2PZ37AVM_input" in proj[0]["message"],"exact projection diagnostic differs")
    require(all(114<=d["line"]<=120 for d in proj) and {d["line"] for d in fields}=={182,185},"field diagnostic scope differs")
    affected=[x["name"] for x in rows if x["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]
    new=source_fix(text)
    require(warm.blob(new.encode())==json.loads((P2/"R1-terminal-job-observation.json").read_text())["expected_repair_blob"],"R2 repair bytes differ")
    warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"source_sha256":sha(raw),"complete":True,"all_diagnostics":cov["all_diagnostics"],"affected_declarations":affected,"projection_unfold_order":"unfold sector before Haar projector so both sides are expanded","direct_field_sites":sorted({d["line"] for d in fields}),"other_diagnostics":"unresolved pending corrected full-source evaluation","independent_obstruction_status":"NOT_ESTABLISHED","new_blob":warm.blob(new.encode())})
    return {"old_text":text,"new_text":new,"rule":"observed_projection_unfold_order_and_field_spelling","error":errors[0],"covered_slots":affected,"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}

def host_r2():
    r1_host()
    root=Path.cwd();pack=json.loads((P/"pack-r1.json").read_text());group=pack["groups"][0]
    template=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    raw,rec,history=checkpoint_r1(root,pack,group,template)
    new=source_fix(raw.decode())
    require(warm.blob(new.encode())==history["expected_repair_blob"],"exact repaired source blob differs")
    require(warm.source_contract(new)==warm.source_contract(notation_fix(template.decode())),"repaired target differs")
    require(raw.decode().split("theorem p4Q2PZ37AVN_context_project",1)[0]==new.split("theorem p4Q2PZ37AVN_context_project",1)[0],"earlier declarations changed")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",new),"forbidden repaired source")
    print("CODEAI_AVN_R2_HOST_REGRESSION PASS: exact R1 source and full 28-row terminal inventory; one definition unfolding order and three field spellings; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host_r2()
else:
    warm.evaluate=evaluate_avn
    raise SystemExit(warm.main())
