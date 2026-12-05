#!/usr/bin/env python3
"""AWJ native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37awj/codeai-r3-finite-sum-extensionality-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AWJ_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AWJNativeR3"/cid').replace('rec={"group":"AVL"','rec={"group":"AWJ"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the fixed genuine finite-volume Wilson exponential series target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve actual AWI unrestricted signed plaquette character moments, AWH mixed physical-link Haar/Dirac measures and the original canonical Wilson action. Expand the exponential by ordered Fin k plaquette occurrences with the factorial coefficient, remove only terms with an odd integrated physical-link occurrence degree, and prove degree-wise absolute summability and the exact finite-volume partition series using dominated convergence. Do not claim volume-uniform cluster estimates, a continuum limit or a mass gap.").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AWI/AWH/AWG/AUJ and original signed geometry/Wilson system/PZ35C/Wilson plaquette energy, with pinned Mathlib.Analysis.SpecialFunctions.Exponential, MeasureTheory.Integral.DominatedConvergence, Fintype.sum_pow and exact local proof observations").replace("AVK canonical cache is independently certified","AWI canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair is restricted to exact proof bodies; initial recipes preserve declarations")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AWJ-R3-candidate").replace("r9-generator-from-mcp-observation","r3-finite-sum-extensionality").replace("avl-r9-generator-","awj-r3-").replace("AVL-"+'"','AWJ-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AWJ:actual-wilson-exponential-series").replace("AVL:exact-generator-diagnostic","AWJ:exact-source-feedback").replace("AVK:exact-synthesis-index","AWI:actual-original-character-moments").replace("avl-r14-feedback","awj-r3-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the fixed 15-path canonical source observation inventory.
native=replace_one(native,'"maximum_observed_paths":12,',"\"maximum_observed_paths\":15,")
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==15 and set(native_files)==set(pack["baseline_blobs"]), "exact AWJ observation inventory differs")\n    op=obs.seal({')
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":len(intent_text.encode("utf-8")),')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    require(len(intent_text.encode("utf-8"))<=1048576,"HOLD_INTENT_BUDGET")\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
src=replace_one(src,'(?:def|theorem|abbrev) (p4Q2PZ37AWJ_', '(?:structure|inductive|def|theorem|abbrev) (p4Q2PZ37AWJ_')
def require_snapshot_budget(root,pack,native_files):
    b=pack["codeai_repair"]["snapshot_budget"]
    require(set(native_files)==set(pack["baseline_blobs"]) and len(native_files)==b["path_count"],"snapshot paths differ")
    require(all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),"snapshot blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"] and 0<size<=1048576,"snapshot budget differs")
    print("CODEAI_AWJ_EXACT_SNAPSHOT_BYTES",size,flush=True)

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
    with tempfile.TemporaryDirectory(prefix="awj-static-",dir=root/"diagnostics") as temp:
        path=Path(temp)/"Candidate.lean"
        path.write_bytes(raw)
        for script in ("audit_lean_source_integrity.py","audit_changed_lean_preflight.py"):
            subprocess.run([sys.executable,str(root/"scripts"/script),str(path.relative_to(root))],cwd=root,check=True)
        require(path.read_bytes()==raw,"preflight changed source")
    print("CODEAI_AWJ_EXACT_STATIC_PREFLIGHT_SUCCESS "+sha(raw),flush=True)


# Only the exact observed original_partition elaboration annotation is normalized.
# All other theorem headers, imports, and audit declarations remain strict.
R2_EDITS = [["  exact p4Q2PZ37AWI_character_moment C S A\n","  unfold p4Q2PZ37AWJ_tensorMoment\n  exact p4Q2PZ37AWI_character_moment C S A\n"],["        ∑' k : ℕ, OC beta k Finset.univ (fun _ => (1:G)) := by\n","        ∑' k : ℕ,\n          OC (n := n) beta k (Finset.univ : Finset (Edge n))\n            (fun _ : Edge n => (1 : G)) := by\n"],["  exact p4Q2PZ37AWJ_partition_series beta Finset.univ (fun _ => (1:G))\n","  exact p4Q2PZ37AWJ_partition_series (n := n) beta\n    (Finset.univ : Finset (Edge n)) (fun _ : Edge n => (1 : G))\n"]]

R3_EDITS = [["  exact p4Q2PZ37AWI_character_moment C S A\n","  rw [p4Q2PZ37AWI_character_moment C S A]\n  refine Finset.sum_congr ?_ (fun _ _ => rfl)\n  ext x\n  simp only [Finset.mem_univ]\n"],["          OC (n := n) beta k (Finset.univ : Finset (Edge n))\n","          OC beta k (Finset.univ : Finset (Edge n))\n"],["  exact p4Q2PZ37AWJ_partition_series (n := n) beta\n","  exact p4Q2PZ37AWJ_partition_series beta\n"]]

def normalized_contract(text):
    a,b=R2_EDITS[1]
    c=b.replace(R3_EDITS[1][0],R3_EDITS[1][1],1)
    require(c!=b and text.count(a)+text.count(b)+text.count(c)==1,"original_partition exact header differs")
    return warm.source_contract(text.replace(b,a,1).replace(c,a,1))

def checkpoint_r2(root,pack,group,raw):
    import io, zipfile
    cfg=pack["codeai_repair"];ev=cfg["r2_evidence"];ev1=cfg["r1_evidence"]
    arc=Path(os.environ["AWJ_R2_ZIP"]).read_bytes()
    require(len(arc)==ev["zip_bytes"] and sha(arc)==ev["zip_sha256"],"R2 ZIP identity differs")
    with zipfile.ZipFile(io.BytesIO(arc)) as z:
        require(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"R2 ZIP CRC or duplicate members")
        for path,digest in ev["members"].items():
            require(sha(z.read(path))==digest,"R2 member differs: "+path)
        nested=z.read("R1-complete-history/AWJ-R1.zip")
        require(len(nested)==ev1["zip_bytes"] and sha(nested)==ev1["zip_sha256"],"R1 nested archive differs")
        with zipfile.ZipFile(io.BytesIO(nested)) as old:
            require(old.testzip() is None and len(old.namelist())==len(set(old.namelist())),"R1 nested CRC differs")
            for path,digest in ev1["members"].items():
                require(sha(old.read(path))==digest,"R1 nested member differs")
            r1=old.read("AWJ/AWJR1/Candidate.lean").decode()
        assembled=r1
        for a,b in R2_EDITS:
            require(assembled.count(a)==1,"R2 history anchor differs")
            assembled=assembled.replace(a,b,1)
        stem="AWJ/AWJR2A1/"
        require(assembled.encode()==z.read(stem+"Candidate.lean")==raw==z.read("internal-repair/R0/GeneratedHelper.lean.txt"),"R2 exact source differs")
        require(normalized_contract(raw.decode())==warm.source_contract(r1),"R1/R2 target contract differs")
        summ=json.loads(z.read("summary.json"));rec=json.loads(z.read(stem+"receipt.json"))
        cov=json.loads(z.read(stem+"full-source-evaluation.json"))
        obs1=json.loads(z.read(stem+"mcp-observation-1.json"))["result"]["structuredContent"]["result"]
        obs2=json.loads(z.read(stem+"mcp-observation-2.json"))["result"]["structuredContent"]["result"]
        selection=json.loads(z.read("internal-repair/R1/repair-selection.json"))
    require(summ["head"]==ev["source_head"] and summ["baseline_commit"]==pack["baseline_commit"] and summ["mcp_calls"]==6 and summ["records"]==[rec] and not summ["winners"],"R2 summary differs")
    require(rec["sha256"]==sha(raw)==cfg["expected_r2_sha256"] and rec["blob"]==warm.blob(raw)==cfg["candidate_blob"] and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R2 failure binding differs")
    require_full_failure_observation(rec)
    require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,309] and cov["source_lines"]==309 and cov["last_audit_line"]==309 and cov["expected_declarations"]==cov["accounted_declarations"]==30 and [row["name"] for row in cov["rows"]]==group["declarations"],"R2 complete coverage differs")
    require(obs1["partial"] is True and obs2["partial"] is False and obs2.get("still_elaborating_lines") in (None,[]),"R2 raw terminal states differ")
    ds=cov["all_diagnostics"]
    require(ds==rec["mcp_diagnostics"]==complete_errors(rec,raw) and len(ds)==2 and [d["line"] for d in ds]==[135,270] and all(d["severity"]=="error" for d in ds),"R2 diagnostic inventory differs")
    observed=[dict(d,origin="real_lean_mcp") for d in obs2["items"] if d["severity"]=="error"]
    require(observed==ds,"R2 raw terminal diagnostic mismatch")
    require("Classical.propDecidable" in ds[0]["message"] and "instDecidableEqFin" in ds[0]["message"] and "Invalid argument name" in ds[1]["message"] and "p4Q2PZ37AWJ_orderCoefficient" in ds[1]["message"],"R2 exact obstruction differs")
    require(sum(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"])==21 and sum(row["status"]=="AXIOM_OBSTRUCTION" for row in cov["rows"])==9,"R2 affected scope differs")
    require(selection["edits"]=={} and len(selection["unresolved"])==2 and all(x["reason"]=="no admitted local trial" for x in selection["unresolved"]),"R2 local trial evidence differs")
    return rec

def exact_extensional_fix(raw,rec,pack):
    require_full_failure_observation(rec)
    cfg=pack["codeai_repair"]
    require(sha(raw)==rec["sha256"]==cfg["r2_evidence"]["members"]["AWJ/AWJR2A1/Candidate.lean"],"R2 source binding differs")
    text=raw.decode()
    for a,b in R3_EDITS:
        require(text.count(a)==1 and a!=b,"R3 exact anchor differs")
        text=text.replace(a,b,1)
    require(normalized_contract(text)==normalized_contract(raw.decode()),"R3 normalized contract differs")
    result=text.encode()
    require(len(text.splitlines())==312 and sha(result)==cfg["expected_r3_sha256"] and warm.blob(result)==cfg["expected_r3_blob"],"R3 exact candidate differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",text),"forbidden source")
    return result

def diagnostic_helper_edit(failure):
    if failure.stage=="exact_extensional":
        rec=failure.record;raw=failure.raw
        new=exact_extensional_fix(raw,rec,failure.pack)
        ds=complete_errors(rec,raw)
        affected=[r["name"] for r in rec["full_source_evaluation"]["rows"] if r["status"]!="AXIOM_OBSERVED_STANDARD_ONLY"]
        warm.write_json(failure.output/"all-observed-obstruction-classification.json",{"complete":True,"source_sha256":sha(raw),"all_terminal_diagnostics":ds,"affected":affected,"classification":{"135":"Finset.univ extensional equality across Pi Fintype DecidableEq instances","270":"typed boundary arguments infer lattice n without named binder"},"exact_edits":R3_EDITS,"result_sha256":sha(new),"old_source_replayed":False})
        return {"old_text":raw.decode(),"new_text":new.decode(),"rule":"terminal_exact_extensional","error":ds[0],"covered_slots":affected,"expected_helper_sha256":sha(raw),"observed_source_sha256":sha(raw)}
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

def evaluate_awj(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AWJ"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        old_rec=checkpoint_r2(root,pack,group,template)
        prior=output/"R2-complete-history";prior.mkdir(exist_ok=False)
        (prior/"AWJ-R2.zip").write_bytes(Path(os.environ["AWJ_R2_ZIP"]).read_bytes())
        seen.add(sha(template))
        seen.add(cfg["r1_evidence"]["members"]["AWJ/AWJR1/Candidate.lean"])
        print("CODEAI_AWJ_R3_R1_R2_COMPLETE_REUSED "+json.dumps({"r1_run":47479458840,"r2_run":47490792020,"declarations":30,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R0";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="exact_extensional",record=old_rec,raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AWJR3Extensional")
        require(raw==exact_extensional_fix(template,old_rec,pack),"native repair differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            static_preflight(root,raw)
            cid="AWJR3A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWJ"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AWJ.lean").write_bytes(raw);warm.require_exact_source(green/"AWJ.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWJ"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AWJRepair"+str(i+1))
            require(normalized_contract(raw.decode())==normalized_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r3.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    rec=checkpoint_r2(root,pack,group,raw)
    fixed=exact_extensional_fix(raw,rec,pack)
    coverage=source_evaluation_inventory(fixed,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    static_preflight(root,fixed)
    print("CODEAI_AWJ_R3_HOST_REGRESSION PASS: exact R1/R2 archives, terminal diagnostics, bounded normalized header, static audit and partial barrier; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_awj
    raise SystemExit(warm.main())
