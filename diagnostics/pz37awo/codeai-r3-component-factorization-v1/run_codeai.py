#!/usr/bin/env python3
"""AWO native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37awo/codeai-r3-component-factorization-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AWO_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AWONativeR3"/cid').replace('rec={"group":"AVL"','rec={"group":"AWO"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the exact genuine connected-component Haar moment factorization target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve actual AWN components, AWK boundary slots and mixed Haar/Dirac product measures. Prove holonomy support congruence, continuous component functions, disjoint coordinate independence and genuine moment factorization by finite induction. No cluster expansion, uniform or continuum estimate.").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AWN/AWM/AWK/AWH/AWJ, pinned Mathlib iIndepFun_pi, iIndepFun.indepFun_finset, IndepFun.comp, IndepFun.integral_fun_mul_eq_mul_integral, Finset.prod_pow_eq_pow_sum and exact local proof observations").replace("AVK canonical cache is independently certified","AWN canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair preserves all statements and proof bodies for the exact three observed unused section instance warnings; explicitly include the named existing instance, or use bounded proof-body repair for subsequent actual diagnostics")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AWO-R3-candidate").replace("r9-generator-from-mcp-observation","r3-observed-explicit-instance-component-factorization").replace("avl-r9-generator-","awo-r3-").replace("AVL-"+'"','AWO-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AWO:genuine-component-factorization").replace("AVL:exact-generator-diagnostic","AWO:exact-source-feedback").replace("AVK:exact-synthesis-index","AWN:actual-worldsheet-components").replace("avl-r14-feedback","awo-r3-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the fixed 13-path canonical source observation inventory.
native=replace_one(native,'"maximum_observed_paths":12,','"maximum_observed_paths":13,')
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==13 and set(native_files)==set(pack["baseline_blobs"]), "exact AWO observation inventory differs")\n    op=obs.seal({')
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":len(intent_text.encode("utf-8")),')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    require(len(intent_text.encode("utf-8"))<=1048576,"HOLD_INTENT_BUDGET")\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
src=replace_one(src,'(?:def|theorem|abbrev) (p4Q2PZ37AWO_', '(?:structure|inductive|def|theorem|abbrev) (p4Q2PZ37AWO_')
def require_snapshot_budget(root,pack,native_files):
    b=pack["codeai_repair"]["snapshot_budget"]
    require(set(native_files)==set(pack["baseline_blobs"]) and len(native_files)==b["path_count"],"snapshot paths differ")
    require(all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),"snapshot blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"] and 0<size<=1048576,"snapshot budget differs")
    print("CODEAI_AWO_EXACT_SNAPSHOT_BYTES",size,flush=True)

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
    with tempfile.TemporaryDirectory(prefix="awo-static-",dir=root/"diagnostics") as temp:
        path=Path(temp)/"Candidate.lean"
        path.write_bytes(raw)
        for script in ("audit_lean_source_integrity.py","audit_changed_lean_preflight.py"):
            subprocess.run([sys.executable,str(root/"scripts"/script),str(path.relative_to(root))],cwd=root,check=True)
        require(path.read_bytes()==raw,"preflight changed source")
    print("CODEAI_AWO_EXACT_STATIC_PREFLIGHT_SUCCESS "+sha(raw),flush=True)

def diagnostic_helper_edit(failure):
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

def evaluate_awo(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AWO"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        out=output/"initial-synthesis";out.mkdir(exist_ok=False)
        context=SimpleNamespace(stage="initial",record={"status":"UNTESTED_AUTHORED_TARGET","sha256":sha(template),"recipe_blob":cfg["recipe_blob"]},raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AWOInitial")
        require(raw.decode()==assemble(root,pack,template),"native initial emission differs")
        require(warm.blob(raw)==cfg["expected_candidate_blob"],"exact AWO authored candidate differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            static_preflight(root,raw)
            cid="AWOR"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWO"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AWO.lean").write_bytes(raw);warm.require_exact_source(green/"AWO.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWO"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AWORepair"+str(i+1))
            require(warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":max(0,len(transitions)-1),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r1.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    new=assemble(root,pack,raw).encode()
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==17,"exact declaration inventory differs")
    static_preflight(root,new)
    print("CODEAI_AWO_HOST_REGRESSION PASS: recipe, target contract, exact static audit, audit inventory and partial barrier; not Lean certification.",flush=True)


# R2 continuation. No replay of R1; consume hash-bound actual archived receipt.
import zipfile

def prior_r1(root,pack,output=None):
    cfg=pack["codeai_repair"]; prior=cfg["prior_evidence"]
    archive=Path(os.environ["R1_EVIDENCE_ZIP"]).read_bytes()
    require(len(archive)==prior["archive_bytes"] and sha(archive)==prior["archive_sha256"],"R1 archive bytes differ")
    with zipfile.ZipFile(Path(os.environ["R1_EVIDENCE_ZIP"])) as z:
        names=z.namelist()
        require(len(names)==len(set(names)) and len([x for x in z.infolist() if not x.is_dir()])==prior["file_count"] and z.testzip() is None,"R1 archive integrity differs")
        for name,digest in prior["files"].items():
            require(name in names and sha(z.read(name))==digest,"R1 evidence file differs: "+name)
        raw=z.read("AWO/AWOR1/Candidate.lean")
        rec=json.loads(z.read("AWO/AWOR1/receipt.json"))
        cov=json.loads(z.read("AWO/AWOR1/full-source-evaluation.json"))
        summary=json.loads(z.read("summary.json"))
        require(z.read("initial-synthesis/GeneratedHelper.lean.txt")==raw,"R1 initial emission differs")
        require(raw==(root/cfg["candidate_path"]).read_bytes() and warm.blob(raw)==cfg["candidate_blob"] and sha(raw)==prior["source_sha256"],"R1 source differs")
        require(rec["source_head"]==prior["head"] and rec["sha256"]==sha(raw) and rec["candidate"]=="AWOR1","R1 receipt binding differs")
        require(rec["status"]=="MCP_OBSTRUCTION" and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["failure_stage"]=="real_lean_mcp","R1 ordered gate differs")
        require(rec["mcp_observation"]["success"] is True and rec["mcp_observation"]["partial"] is False and not rec["mcp_observation"]["errors"],"R1 semantic observation differs")
        require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["source_sha256"]==sha(raw) and cov["observed_scope"]==[1,223] and cov["expected_declarations"]==cov["accounted_declarations"]==17,"R1 coverage differs")
        require(summary["head"]==prior["head"] and summary["baseline_commit"]==pack["baseline_commit"] and len(summary["records"])==1 and summary["records"][0]["full_source_evaluation"]==cov and summary["records"][0]["sha256"]==sha(raw),"R1 summary differs")
        require({x["name"] for x in cov["rows"]}==set(pack["groups"][0]["declarations"]) and all(isinstance(x["axioms"],list) and set(x["axioms"])<={"Classical.choice","Quot.sound","propext"} for x in cov["rows"]),"R1 axiom inventory differs")
        require_full_failure_observation(rec)
    if output is not None:
        (output/"prior-r1-evidence.zip").write_bytes(archive)
        warm.write_json(output/"prior-r1-verification.json",{"archive_sha256":sha(archive),"source_sha256":sha(raw),"run":prior["run"],"job":prior["job"],"artifact":prior["artifact"],"head":prior["head"],"complete":True,"replayed":False,"direct_called_for_r1":False,"file_count":prior["file_count"]})
    return raw,rec

def exact_structural_edit(root,pack,raw,rec):
    cfg=pack["codeai_repair"]; prior=cfg["prior_evidence"]; ds=complete_errors(rec,raw)
    require(sha(raw)==prior["source_sha256"] and len(ds)==3,"not the exact R1 warning set")
    expected=prior["warnings"]; actual={}
    for d in ds:
        msg=d["message"]; name=next((n for n in expected if ("p4Q2PZ37AWO_"+n+"\x60") in msg),None)
        require(name is not None and name not in actual and d["line"]==expected[name] and d["severity"]=="warning" and d["origin"]=="real_lean_mcp" and "automatically included section variable(s) unused" in msg and "[NeZero n]" in msg and "linter.unusedSectionVars" in msg,"not the observed section instance warning")
        actual[name]=d["line"]
    require(actual==expected and len(rec["full_source_evaluation"]["all_diagnostics"])==3,"R1 diagnostics differ")
    old=raw.decode()
    def replace_exact(s,a,b):
        require(s.count(a)==1,"structural repair anchor differs")
        return s.replace(a,b,1)
    new=replace_exact(old,"variable {n : ℕ} [NeZero n]\n","variable {n : ℕ} [hn : NeZero n]\n")
    for name in expected:
        marker="\ntheorem p4Q2PZ37AWO_"+name+" "
        new=replace_exact(new,marker,"\ninclude hn in"+marker)
    # Explicit inclusion is the pinned Lean linter's intentional-variable case.
    # It retains the original instance binder and does not change any proof body.
    require(warm.source_contract(new)==warm.source_contract(old),"R2 public statement contract changed")
    inverse=new.replace("variable {n : ℕ} [hn : NeZero n]\n","variable {n : ℕ} [NeZero n]\n",1)
    for name in expected:
        marker="\ntheorem p4Q2PZ37AWO_"+name+" "
        inverse=replace_exact(inverse,"\ninclude hn in"+marker,marker)
    require(inverse==old,"R2 change exceeds exact structural edit")
    target=(root/cfg["expected_candidate_path"]).read_bytes()
    require(new.encode()==target and warm.blob(target)==cfg["expected_candidate_blob"],"R2 expected bytes differ")
    return new,ds

_previous_diagnostic_helper_edit=diagnostic_helper_edit
def diagnostic_helper_edit(failure):
    cfg=failure.pack["codeai_repair"]
    if sha(failure.raw)==cfg["prior_evidence"]["source_sha256"]:
        require(failure.stage=="observed_full_source_repair","R1 repair must consume actual observation")
        require_full_failure_observation(failure.record)
        new,ds=exact_structural_edit(failure.root,failure.pack,failure.raw,failure.record)
        names=list(cfg["prior_evidence"]["warnings"])
        warm.write_json(failure.output/"structural-repair.json",{"source_sha256":sha(failure.raw),"result_sha256":sha(new),"actual_diagnostics":ds,"covered_slots":names,"explicit_inclusion":True,"same_statement_contract":True,"inverse_byte_equality":True,"proof_bodies_unchanged":True,"pinned_linter":cfg["prior_evidence"]["lean_linter_source"],"certified":False})
        return {"old_text":failure.raw.decode(),"new_text":new,"rule":"observed_unused_section_instance_explicit_inclusion","error":ds[0],"covered_slots":names,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}
    return _previous_diagnostic_helper_edit(failure)

def evaluate_r2(root,output,pack,groups,client):
    start=time.monotonic(); cfg=pack["codeai_repair"]; group,entries=groups["AWO"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[]; transitions=[]; winners={}; seen=set(); reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"R2 baseline differs")
        prior,rec=prior_r1(root,pack,output)
        require(entries[0][1]==prior,"R1 group source differs")
        seen.add(sha(prior))
        out=output/"internal-repair"/"R1-to-R2"; out.mkdir(parents=True,exist_ok=False)
        failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=prior,helper=prior,root=root,pack=pack,output=out)
        raw,transition=native_helper_repair(root,pack,failure,out,"AWORepair1")
        require(warm.blob(raw)==cfg["expected_candidate_blob"] and warm.source_contract(raw.decode())==warm.source_contract(prior.decode()),"native R2 output differs")
        transitions.append(transition); warm.write_json(output/"internal-transitions.json",transitions)
        contract=warm.source_contract(raw.decode())
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw)); static_preflight(root,raw)
            cid="AWOR"+str(i+2)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWO"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN"; green.mkdir(exist_ok=False)
                (green/"AWO.lean").write_bytes(raw); warm.require_exact_source(green/"AWO.lean",rec["sha256"])
                rec["gate_order"].append("output"); warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWO"]=rec["sha256"]; break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+2)); out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,transition=native_helper_repair(root,pack,failure,out,"AWORepair"+str(i+2))
            require(warm.source_contract(raw.decode())==contract,"repair changed target")
            transitions.append(transition); warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"prior_r1_replayed":False,"prior_r1_artifact":cfg["prior_evidence"]["artifact"],"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host_r2():
    root=Path.cwd(); pack=json.loads((P/"pack-r2.json").read_text())
    raw,rec=prior_r1(root,pack)
    new,ds=exact_structural_edit(root,pack,raw,rec)
    coverage=source_evaluation_inventory(new.encode(),pack["groups"][0]["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    static_preflight(root,new.encode())
    print("CODEAI_AWO_R2_HOST_REGRESSION PASS: archived R1 exact bytes; exact three intentional instance inclusions; original statement contract and inverse source equality; partial barrier; not Lean certification.",flush=True)


# R3: the actual R2 observation contradicts the earlier include prediction.
# Keep the old instance parameter but bind it explicitly on each affected theorem.
def prior_r2(root,pack,output=None):
    cfg=pack["codeai_repair"]; prior=cfg["prior_r2"]
    archive=Path(os.environ["R2_EVIDENCE_ZIP"]).read_bytes()
    require(len(archive)==prior["archive_bytes"] and sha(archive)==prior["archive_sha256"],"R2 archive bytes differ")
    raw1,rec1=prior_r1(root,pack)
    with zipfile.ZipFile(Path(os.environ["R2_EVIDENCE_ZIP"])) as z:
        names=z.namelist()
        require(len(names)==len(set(names)) and z.testzip() is None,"R2 archive integrity differs")
        require(z.read("prior-r1-evidence.zip")==Path(os.environ["R1_EVIDENCE_ZIP"]).read_bytes(),"nested R1 evidence differs")
        raw=z.read("AWO/AWOR2/Candidate.lean")
        rec=json.loads(z.read("AWO/AWOR2/receipt.json"))
        cov=json.loads(z.read("AWO/AWOR2/full-source-evaluation.json"))
        summary=json.loads(z.read("summary.json"))
        require(raw==(root/prior["source_path"]).read_bytes() and warm.blob(raw)==prior["source_blob"] and sha(raw)==prior["source_sha256"],"R2 source differs")
        require(rec["source_head"]==prior["head"] and rec["sha256"]==sha(raw) and rec["candidate"]=="AWOR2","R2 receipt binding differs")
        require(rec["status"]=="MCP_OBSTRUCTION" and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["failure_stage"]=="real_lean_mcp","R2 ordered gate differs")
        require(rec["mcp_observation"]["success"] is True and rec["mcp_observation"]["partial"] is False and not rec["mcp_observation"]["errors"],"R2 semantic observation differs")
        require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["source_sha256"]==sha(raw) and cov["observed_scope"]==[1,226] and cov["expected_declarations"]==cov["accounted_declarations"]==17,"R2 coverage differs")
        require(summary["head"]==prior["head"] and summary["baseline_commit"]==pack["baseline_commit"] and len(summary["records"])==1 and summary["records"][0]["full_source_evaluation"]==cov and summary["records"][0]["sha256"]==sha(raw) and summary["prior_r1_replayed"] is False,"R2 summary differs")
        ax1={x["name"]:x["axioms"] for x in rec1["full_source_evaluation"]["rows"]}
        ax2={x["name"]:x["axioms"] for x in cov["rows"]}
        require(ax1==ax2 and set(ax2)==set(pack["groups"][0]["declarations"]) and all(isinstance(a,list) and set(a)<={"Classical.choice","Quot.sound","propext"} for a in ax2.values()),"R1/R2 axiom inventory differs")
        require_full_failure_observation(rec)
        evidence_names=["AWO/AWOR2/Candidate.lean","AWO/AWOR2/receipt.json","AWO/AWOR2/full-source-evaluation.json","AWO/AWOR2/mcp-observation-1.json","summary.json"]
        hashes={n:sha(z.read(n)) for n in evidence_names}
    if output is not None:
        (output/"prior-r2-evidence.zip").write_bytes(archive)
        warm.write_json(output/"prior-r2-verification.json",{"archive_sha256":sha(archive),"source_sha256":sha(raw),"run":prior["run"],"job":prior["job"],"artifact":prior["artifact"],"head":prior["head"],"complete":True,"replayed":False,"prior_r1_replayed":False,"same_axiom_sets":True,"files":hashes})
    return raw,rec

def explicit_instance_edit(root,pack,raw,rec):
    cfg=pack["codeai_repair"]; prior=cfg["prior_r2"]; ds=complete_errors(rec,raw)
    require(sha(raw)==prior["source_sha256"] and len(ds)==3,"not exact R2 diagnostics")
    expected=prior["warnings"]; actual={}
    for d in ds:
        msg=d["message"]; name=next((n for n in expected if ("p4Q2PZ37AWO_"+n+"\x60") in msg),None)
        require(name is not None and name not in actual and d["line"]==expected[name] and d["severity"]=="warning" and d["origin"]=="real_lean_mcp" and "automatically included section variable(s) unused" in msg and "\n  hn\n" in msg and "linter.unusedSectionVars" in msg,"not the observed R2 section instance warning")
        actual[name]=d["line"]
    require(actual==expected and len(rec["full_source_evaluation"]["all_diagnostics"])==3,"R2 diagnostics differ")
    def exact(s,a,b):
        require(s.count(a)==1,"R3 structural anchor differs")
        return s.replace(a,b,1)
    old=raw.decode(); new=old
    for name in expected:
        decl="theorem p4Q2PZ37AWO_"+name+" "
        new=exact(new,"include hn in\n"+decl,"omit hn in\n"+decl+"[NeZero n] ")
    inverse=new
    for name in expected:
        decl="theorem p4Q2PZ37AWO_"+name+" "
        inverse=exact(inverse,"omit hn in\n"+decl+"[NeZero n] ","include hn in\n"+decl)
    require(inverse==old,"R3 inverse exact source equality failed")
    # The old automatically inserted instance is replaced, not dropped or duplicated.
    # Every other header, proof body, import and audit command stays byte-identical.
    norm=new
    for name in expected:
        decl="theorem p4Q2PZ37AWO_"+name+" "
        norm=exact(norm,decl+"[NeZero n] ",decl)
    require(warm.source_contract(norm)==warm.source_contract(old),"R3 normalized source contract changed")
    target=(root/cfg["expected_candidate_path"]).read_bytes()
    require(new.encode()==target and warm.blob(target)==cfg["expected_candidate_blob"],"R3 expected bytes differ")
    return new,ds

_r2_diagnostic_helper_edit=diagnostic_helper_edit
def diagnostic_helper_edit(failure):
    cfg=failure.pack["codeai_repair"]
    if sha(failure.raw)==cfg["prior_r2"]["source_sha256"]:
        require(failure.stage=="observed_full_source_repair","R2 repair must consume actual observation")
        require_full_failure_observation(failure.record)
        new,ds=explicit_instance_edit(failure.root,failure.pack,failure.raw,failure.record)
        names=list(cfg["prior_r2"]["warnings"])
        warm.write_json(failure.output/"structural-repair.json",{"source_sha256":sha(failure.raw),"result_sha256":sha(new),"actual_diagnostics":ds,"covered_slots":names,"explicit_instance_binder":True,"omit_old_section_instance":True,"normalized_statement_contract":True,"inverse_byte_equality":True,"proof_bodies_unchanged":True,"prior_include_failed":True,"certified":False})
        return {"old_text":failure.raw.decode(),"new_text":new,"rule":"observed_unused_section_instance_rebind_explicitly","error":ds[0],"covered_slots":names,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}
    require(sha(failure.raw)!=cfg["prior_evidence"]["source_sha256"],"R1 must not be replayed")
    return _r2_diagnostic_helper_edit(failure)

def evaluate_r3(root,output,pack,groups,client):
    start=time.monotonic(); cfg=pack["codeai_repair"]; group,entries=groups["AWO"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[]; transitions=[]; winners={}; seen=set(); reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"R3 baseline differs")
        prior,rec=prior_r2(root,pack,output)
        require(entries[0][1]==prior,"R2 group source differs")
        seen.update([sha(prior),cfg["prior_evidence"]["source_sha256"]])
        out=output/"internal-repair"/"R2-to-R3"; out.mkdir(parents=True,exist_ok=False)
        failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=prior,helper=prior,root=root,pack=pack,output=out)
        raw,transition=native_helper_repair(root,pack,failure,out,"AWORepair2")
        require(warm.blob(raw)==cfg["expected_candidate_blob"],"native R3 output differs")
        transitions.append(transition); warm.write_json(output/"internal-transitions.json",transitions)
        contract=warm.source_contract(raw.decode())
        old_axioms={x["name"]:x["axioms"] for x in rec["full_source_evaluation"]["rows"]}
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw)); static_preflight(root,raw)
            cid="AWOR"+str(i+3)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWO"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                for key in ("full_source_evaluation","direct_full_source_evaluation"):
                    require({x["name"]:x["axioms"] for x in rec[key]["rows"]}==old_axioms,"prior observed axiom sets changed")
                green=output/"GREEN"; green.mkdir(exist_ok=False)
                (green/"AWO.lean").write_bytes(raw); warm.require_exact_source(green/"AWO.lean",rec["sha256"])
                rec["gate_order"].append("output"); warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWO"]=rec["sha256"]; break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+3)); out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,transition=native_helper_repair(root,pack,failure,out,"AWORepair"+str(i+3))
            require(warm.source_contract(raw.decode())==contract,"repair changed target")
            transitions.append(transition); warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"prior_r1_replayed":False,"prior_r2_replayed":False,"prior_r2_artifact":cfg["prior_r2"]["artifact"],"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host_r3():
    root=Path.cwd(); pack=json.loads((P/"pack-r3.json").read_text())
    raw,rec=prior_r2(root,pack)
    new,ds=explicit_instance_edit(root,pack,raw,rec)
    coverage=source_evaluation_inventory(new.encode(),pack["groups"][0]["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    static_preflight(root,new.encode())
    print("CODEAI_AWO_R3_HOST_REGRESSION PASS: archived R1/R2 bytes, exact R2 warning set, explicit instance replacement, normalized contract and inverse source equality; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host_r3()
else:
    warm.evaluate=evaluate_r3
    raise SystemExit(warm.main())
