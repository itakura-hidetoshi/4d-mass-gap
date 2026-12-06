#!/usr/bin/env python3
"""R2: exact complete R1 observation; structural notation repair before tactic search."""
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
P2=Path("diagnostics/pz37avm/codeai-r2-exact-notation-repair-v1")
R1=Path("diagnostics/pz37avm/codeai-r1-shared-pair-block-v1/run_codeai.py")
r1_bytes=R1.read_bytes()
assert hashlib.sha1(b"blob "+str(len(r1_bytes)).encode()+b"\0"+r1_bytes).hexdigest()=="e8b88d3dc6391191a4ef1c4203bd930466c990d5"
r1_source=r1_bytes.decode()
r1_tail='\nif "--host-regression" in sys.argv:\n    host()\nelse:\n    warm.evaluate=evaluate_avm\n    raise SystemExit(warm.main())\n'
assert r1_source.endswith(r1_tail)
r1_source=r1_source[:-len(r1_tail)]
def r2_replace(a,b):
    global r1_source
    assert r1_source.count(a)==1,"R1 adapter anchor differs: "+a[:100]
    r1_source=r1_source.replace(a,b,1)
r2_replace("Repair is restricted to exact proof bodies; initial recipes preserve declarations","Repairs preserve mathematical declarations; an exact observed notation scope or field spelling may be repaired before proof-body search")
r2_replace("PZ37AVM-R1-candidate","PZ37AVM-R2-candidate")
r2_replace("avm-r1-feedback","avm-r2-feedback")
r2_replace('''        template=entries[0][1]
        out=output/"initial-synthesis";out.mkdir(exist_ok=False)
        context=SimpleNamespace(stage="initial",record={"status":"UNTESTED_AUTHORED_TARGET","sha256":sha(template),"recipe_blob":cfg["recipe_blob"]},raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVMInitial")
        require(raw.decode()==assemble(root,pack,template),"native initial emission differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):''','''        old,old_rec,history=checkpoint_r1(root,pack,group,entries[0][1])
        template=syntax_fix(entries[0][1].decode()).encode()
        previous=output/"R1-complete-history";previous.mkdir(exist_ok=False)
        warm.write_json(previous/"terminal-job-observation.json",history)
        (previous/"Candidate.lean").write_bytes(old)
        print("CODEAI_AVM_R2_R1_COMPLETE_REUSED "+json.dumps({"run":history["run_id"],"source_sha256":sha(old),"declarations":39,"diagnostics":186,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R1";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="notation_scope",record=old_rec,raw=old,helper=old,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AVMR2Notation")
        require(raw.decode()==syntax_fix(old.decode()) and warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"native notation emission differs")
        transitions.append(receipt)
        seen.add(sha(old))
        for i in range(cfg["max_internal_rounds"]):''')
r2_replace('cid="AVMR"+str(i+1)','cid="AVMR2A"+str(i+1)')
r2_replace('require(i<cfg["max_internal_rounds"] and client.calls','require(len(transitions)<cfg["max_internal_rounds"] and client.calls')
r2_replace('out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)','out=output/"internal-repair"/("R"+str(len(transitions)+1));out.mkdir(parents=True,exist_ok=False)')
r2_replace('"AVMRepair"+str(i+1)','"AVMR2Repair"+str(i+1)')
r2_replace('"internal_repair_count":max(0,len(transitions)-1)','"internal_repair_count":len(transitions)')
exec(compile(r1_source,str(R1),"exec"),globals())
r1_edit=diagnostic_helper_edit
r1_host=host

ANCHOR='local notation "X2" => (p4Q2PZ37AVM_resolution2 a b c d q j k l m s)\n'
ADDED=ANCHOR+'local notation "Ix" => p4Q2PZ37AVM_index\n'
def syntax_fix(text):
    require(text.count(ANCHOR)==1 and text.count('local notation "Ix" => p4Q2PZ37AVM_index\n')==1,"old notation scope differs")
    require(text.index('local notation "Ix" => p4Q2PZ37AVM_index\n')<text.index("end Restrict")<text.index("section Genuine"),"Ix scope is not the observed one")
    require(text.count("X1.F")==text.count("X2.F")==1 and text.count("F.transpose")==2,"field occurrence inventory differs")
    new=text.replace(ANCHOR,ADDED,1).replace("X1.F","(X1).F",1).replace("X2.F","(X2).F",1).replace("F.transpose","(F).transpose")
    require(new.replace(ADDED,ANCHOR,1).replace("(X1).F","X1.F",1).replace("(X2).F","X2.F",1).replace("(F).transpose","F.transpose")==text,"unintended source change")
    return new

def checkpoint_r1(root,pack,group,template):
    history=json.loads((root/P2/"R1-terminal-job-observation.json").read_text())
    rec=json.loads(history["observation_log_line"].split("CODEAI_INTERNAL_OBSERVATION ",1)[1])
    tr=json.loads(history["initial_transition_log_line"].split("CODEAI_INTERNAL_REPAIR_GENERATED ",1)[1])
    raw=assemble(root,pack,template).encode()
    require(history["source_head"]==rec["source_head"]=="b7f5e705b494b8be06a80ef4b4263fa2cd98ea1a" and history["run_id"]==47069061640 and history["job_id"]==144123582652 and history["artifact_id"]==15703751045 and history["artifact_bytes_reobserved"] is False,"R1 history binding differs")
    require(sha(raw)==rec["sha256"]==tr["new_helper_sha256"]=="2b1c498e159b42a9aa0d06fe49a24cc5c5e7f12d589883b7d17d683a342fcd5a" and warm.blob(raw)==rec["blob"]==history["source_reconstructed_blob"]=="b48851a8f9e5bf53bd015b1468f2be08392f9e8c","R1 exact source reconstruction differs")
    require(tr["native_status"]=="ready" and tr["input_kind"]=="initial" and tr["covered_slots"]==pack["codeai_repair"]["slots"] and tr["prior_source_sha256"]==sha(template),"R1 initial native emission differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"];rows=cov["rows"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["accounted_declarations"]==39 and cov["observed_scope"]==[1,342] and cov["last_audit_line"]==342 and [x["name"] for x in rows]==group["declarations"] and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False and len(cov["all_diagnostics"])==186 and len(complete_errors(rec,raw))==185,"R1 complete scope differs")
    require(all(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for x in rows[:27]) and all(x["status"]!="AXIOM_OBSERVED_STANDARD_ONLY" for x in rows[27:]),"R1 declaration partition differs")
    return raw,rec,history

def diagnostic_helper_edit(failure):
    if failure.stage!="notation_scope":
        return r1_edit(failure)
    rec=failure.record;raw=failure.raw
    require_full_failure_observation(rec)
    errors=complete_errors(rec,raw);cov=rec["full_source_evaluation"]
    rows=cov["rows"]
    text=raw.decode();ls=text.splitlines()
    expected={234:"Unknown identifier "+chr(96)+"«X1».F"+chr(96),238:"Unknown identifier "+chr(96)+"«X2».F"+chr(96),269:"Unknown identifier "+chr(96)+"«F».transpose"+chr(96),274:"Unknown identifier "+chr(96)+"«F».transpose"+chr(96)}
    for n,msg in expected.items():
        require(any(d["line"]==n and d["message"]==msg for d in errors),"exact field diagnostic missing")
    ix=[d for d in errors if d["message"].startswith("Unknown identifier "+chr(96)+"Ix"+chr(96))]
    require({d["line"] for d in ix}=={241,245,260,279,287} and all("Ix" in ls[d["line"]-1] for d in ix),"exact Ix diagnostic scope differs")
    affected=[x["name"] for x in rows if x["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]
    require(len(affected)==12 and len(cov["all_diagnostics"])==186,"complete obstruction inventory differs")
    new=syntax_fix(text)
    require(warm.blob(new.encode())==json.loads((P2/"R1-terminal-job-observation.json").read_text())["expected_repair_blob"],"R2 repair bytes differ")
    # Remaining free-variable errors, timeout and synthetic-axiom dependencies
    # are recorded as unresolved until the entire corrected source is observed.
    warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"source_sha256":sha(raw),"complete":True,"all_diagnostics":cov["all_diagnostics"],"affected_declarations":affected,"direct_notation_sites":sorted(expected),"direct_ix_sites":sorted({d["line"] for d in ix}),"other_diagnostics":"unresolved pending re-elaboration of corrected context","independent_obstruction_status":"NOT_ESTABLISHED","new_blob":warm.blob(new.encode())})
    return {"old_text":text,"new_text":new,"rule":"exact_observed_notation_scope_and_field_spelling","error":errors[0],"covered_slots":affected,"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}

def host_r2():
    r1_host()
    root=Path.cwd();pack=json.loads((P/"pack-r1.json").read_text());group=pack["groups"][0]
    template=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    raw,rec,history=checkpoint_r1(root,pack,group,template)
    new=syntax_fix(raw.decode())
    require(warm.blob(new.encode())==history["expected_repair_blob"],"exact repaired source blob differs")
    require(warm.source_contract(new)==warm.source_contract(syntax_fix(template.decode())),"repaired target differs")
    require(raw.decode().split("theorem p4Q2PZ37AVM_pathL_ident",1)[0]==new.split("theorem p4Q2PZ37AVM_pathL_ident",1)[0].replace(ADDED,ANCHOR,1),"earlier declarations changed")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",new),"forbidden repaired source")
    print("CODEAI_AVM_R2_HOST_REGRESSION PASS: exact 342-line R1 source and complete 39-row observation; only notation scope and four field spellings; proof bodies unchanged; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host_r2()
else:
    warm.evaluate=evaluate_avm
    raise SystemExit(warm.main())
