#!/usr/bin/env python3
"""AWM native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37awm/codeai-r2-explicit-subtype-tsum-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AWM_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AWMNativeR2"/cid').replace('rec={"group":"AVL"','rec={"group":"AWM"')
# The pinned native synthesis boundary admits initial recipes and genuine
# terminal-feedback repairs. An initial target has no fabricated error.
start=src.index("def native_helper_repair(")
end=src.index("\ndef native_proof_repair(",start)
native=src[start:end]
def replace_one(s,a,b):
    assert s.count(a)==1,"native adapter anchor differs: "+a[:80]
    return s.replace(a,b,1)
native=replace_one(native,'errors=complete_errors(failure.record,failure.raw)','errors=failure.record["full_source_evaluation"]["all_diagnostics"] if failure.stage=="r1_explicit_subtype_tsum" else complete_errors(failure.record,failure.raw)')
native=replace_one(native,'"failed_helper_utf8":failure.helper.decode(),"failed_helper_sha256":sha(failure.helper),','"prior_source_utf8":failure.helper.decode(),"prior_source_sha256":sha(failure.helper),')
native=replace_one(native,'"actual_failed_source_sha256":sha(failure.raw)','"actual_input_sha256":sha(failure.raw)')
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct the exact individual-profile absolute summability and rearrangement target from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve actual AWL factorial weights, physical degrees, mixed Haar/Dirac moments and coefficients. Bound each actual moment by one, count the degree fibers, prove degree-stratified absolute bounds and reindex the absolutely summable profile series. No volume-uniform or continuum estimate.").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AWL/AWK/AWJ/AWI/AWH, pinned Mathlib Finset.sum_fiberwise_of_maps_to, summable_sigma_of_nonneg, Equiv.summable_iff, Summable.tsum_sigma and exact local proof observations").replace("AVK canonical cache is independently certified","AWL canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair is restricted to exact proof bodies; initial recipes preserve declarations")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AWM-R2-candidate").replace("r9-generator-from-mcp-observation","r2-explicit-subtype-tsum").replace("avl-r9-generator-","awm-r2-").replace("AVL-"+'"','AWM-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AWM:individual-profile-absolute-series").replace("AVL:exact-generator-diagnostic","AWM:exact-source-feedback").replace("AVK:exact-synthesis-index","AWK:actual-multiplicity-fiber-descent").replace("avl-r14-feedback","awm-r2-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the fixed 11-path canonical source observation inventory.
native=replace_one(native,'"maximum_observed_paths":12,',"\"maximum_observed_paths\":11,")
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==11 and set(native_files)==set(pack["baseline_blobs"]), "exact AWM observation inventory differs")\n    op=obs.seal({')
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":len(intent_text.encode("utf-8")),')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    require(len(intent_text.encode("utf-8"))<=1048576,"HOLD_INTENT_BUDGET")\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
src=replace_one(src,'(?:def|theorem|abbrev) (p4Q2PZ37AWM_', '(?:structure|inductive|def|theorem|abbrev) (p4Q2PZ37AWM_')
def require_snapshot_budget(root,pack,native_files):
    b=pack["codeai_repair"]["snapshot_budget"]
    require(set(native_files)==set(pack["baseline_blobs"]) and len(native_files)==b["path_count"],"snapshot paths differ")
    require(all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),"snapshot blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"] and 0<size<=1048576,"snapshot budget differs")
    print("CODEAI_AWM_EXACT_SNAPSHOT_BYTES",size,flush=True)

exec(compile(src,str(R14),"exec"),globals())


def checkpoint_r1(root,pack,group,raw):
    import zipfile,io
    cfg=pack["codeai_repair"];ev=cfg["r1_evidence"]
    arc=Path(os.environ["AWM_R1_ZIP"]).read_bytes()
    require(len(arc)==ev["zip_bytes"] and sha(arc)==ev["zip_sha256"],"R1 archive identity differs")
    with zipfile.ZipFile(io.BytesIO(arc)) as z:
        require(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"R1 CRC or duplicate names")
        for path,digest in ev["members"].items():
            require(sha(z.read(path))==digest,"R1 member differs: "+path)
        stem="AWM/AWMR1/"
        require(raw==z.read(stem+"Candidate.lean")==z.read("initial-synthesis/GeneratedHelper.lean.txt"),"R1 exact source differs")
        summ=json.loads(z.read("summary.json"));rec=json.loads(z.read(stem+"receipt.json"))
        cov=json.loads(z.read(stem+"full-source-evaluation.json"))
        ob=json.loads(z.read(stem+"mcp-observation-1.json"))["result"]["structuredContent"]["result"]
        selection=json.loads(z.read("internal-repair/R1/repair-selection.json"))
    require(summ["head"]==rec["source_head"]==ev["source_head"] and summ["baseline_commit"]==pack["baseline_commit"] and summ["mcp_calls"]==5 and summ["records"]==[rec] and not summ["winners"],"R1 summary binding differs")
    require(rec["sha256"]==sha(raw)==ev["members"]["AWM/AWMR1/Candidate.lean"] and rec["blob"]==warm.blob(raw)==cfg["candidate_blob"] and rec["status"]=="MCP_OBSTRUCTION" and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False,"R1 failure binding differs")
    require_full_failure_observation(rec)
    require(cov==rec["full_source_evaluation"] and cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,216] and cov["last_audit_line"]==216 and cov["expected_declarations"]==cov["accounted_declarations"]==15 and [row["name"] for row in cov["rows"]]==group["declarations"],"R1 coverage differs")
    require(ob["partial"] is False and ob.get("still_elaborating_lines") in (None,[]),"R1 raw observation not terminal")
    ds=cov["all_diagnostics"]
    require(ds==rec["mcp_diagnostics"] and [(x["line"],x["severity"]) for x in ds]==[(138,"error"),(154,"error"),(115,"warning")],"R1 diagnostics differ")
    require([dict(x,origin="real_lean_mcp") for x in ob["items"] if x["severity"] in ("error","warning")]==ds,"R1 raw diagnostics differ")
    require(complete_errors(rec,raw)==[x for x in ds if x["severity"]=="error"],"R1 actionable error scope differs")
    require(sum(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for x in cov["rows"])==9 and sum(x["status"]=="DIAGNOSTIC_PRESENT" for x in cov["rows"])==1 and sum(x["status"]=="AXIOM_OBSTRUCTION" for x in cov["rows"])==5,"R1 affected scope differs")
    require(not selection["edits"] and sorted(x["line"] for x in selection["unresolved"])==[138,154],"R1 local trial selection differs")
    return rec

def exact_r2(raw,rec,pack):
    require_full_failure_observation(rec)
    cfg=pack["codeai_repair"];ds=rec["full_source_evaluation"]["all_diagnostics"]
    require(sha(raw)==rec["sha256"]==cfg["r1_evidence"]["members"]["AWM/AWMR1/Candidate.lean"],"R1 source binding differs")
    require([(x["line"],x["severity"]) for x in ds]==[(138,"error"),(154,"error"),(115,"warning")] and all("Did not find an occurrence of the pattern" in d["message"] and "Stratum" in d["message"] for d in ds[:2]) and "Fintype.card_fun" in ds[2]["message"] and "simp argument is unused" in ds[2]["message"],"R2 repair boundary differs")
    old=raw.decode();new=old
    edits=[["  rw [Finset.tsum_subtype]\n  calc\n","  have hs : (∑' m : Stratum n k, ‖Term beta m.1 S A‖) =\n      ∑ m ∈ Profiles n k, ‖Term beta m S A‖ :=\n    Finset.tsum_subtype (Profiles n k) (fun m => ‖Term beta m S A‖)\n  rw [hs]\n  calc\n"],["  rw [Finset.tsum_subtype]\n  unfold p4Q2PZ37AWL_coefficient\n","  have hs : (∑' m : Stratum n k, Term beta m.1 S A) =\n      ∑ m ∈ Profiles n k, Term beta m S A :=\n    Finset.tsum_subtype (Profiles n k) (fun m => Term beta m S A)\n  rw [hs]\n  unfold p4Q2PZ37AWL_coefficient\n"],["    _ = _ := by simp [Fintype.card_fun]\n","    _ = _ := by simp\n"]]
    for before,after in edits:
        require(new.count(before)==1,"R2 proof anchor differs")
        new=new.replace(before,after,1)
    result=new.encode()
    require(warm.source_contract(new)==warm.source_contract(old),"R2 mathematical contract changed")
    require(len(new.splitlines())==222 and len(result)==9674 and sha(result)==cfg["expected_r2_sha256"] and warm.blob(result)==cfg["expected_candidate_blob"],"R2 exact output differs")
    return result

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
    with tempfile.TemporaryDirectory(prefix="awm-static-",dir=root/"diagnostics") as temp:
        path=Path(temp)/"Candidate.lean"
        path.write_bytes(raw)
        for script in ("audit_lean_source_integrity.py","audit_changed_lean_preflight.py"):
            subprocess.run([sys.executable,str(root/"scripts"/script),str(path.relative_to(root))],cwd=root,check=True)
        require(path.read_bytes()==raw,"preflight changed source")
    print("CODEAI_AWM_EXACT_STATIC_PREFLIGHT_SUCCESS "+sha(raw),flush=True)

def diagnostic_helper_edit(failure):
    if failure.stage=="r1_explicit_subtype_tsum":
        new=exact_r2(failure.raw,failure.record,failure.pack)
        ds=failure.record["full_source_evaluation"]["all_diagnostics"]
        names=[row["name"] for row in failure.record["full_source_evaluation"]["rows"] if row["diagnostics"]]
        warm.write_json(failure.output/"structural-repair.json",{"all_diagnostics":ds,"source_sha256":sha(failure.raw),"result_sha256":sha(new),"old_source_replayed":False})
        return {"old_text":failure.raw.decode(),"new_text":new.decode(),"rule":"explicit_subtype_tsum_and_unused_simp","error":ds[0],"covered_slots":names,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}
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

def evaluate_awm(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AWM"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        require(len(entries)==1 and cfg["baseline_ci"]["head_sha"]==pack["baseline_commit"] and cfg["baseline_ci"]["conclusion"]=="success" and cfg["baseline_ci"]["cache_requires_runtime_success"] is True,"initial baseline differs")
        template=entries[0][1]
        old_rec=checkpoint_r1(root,pack,group,template)
        prior=output/"R1-complete-history";prior.mkdir(exist_ok=False)
        (prior/"AWM-R1.zip").write_bytes(Path(os.environ["AWM_R1_ZIP"]).read_bytes())
        seen.add(sha(template))
        print("CODEAI_AWM_R2_R1_COMPLETE_REUSED "+json.dumps({"r1_run":47517831161,"declarations":15,"old_source_replayed":False},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R0";out.mkdir(parents=True,exist_ok=False)
        context=SimpleNamespace(stage="r1_explicit_subtype_tsum",record=old_rec,raw=template,helper=template,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AWMR2ExplicitSubtypeTsum")
        require(raw==exact_r2(template,old_rec,pack),"native exact repair differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            static_preflight(root,raw)
            cid="AWMR2A"+str(i+1)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWM"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AWM.lean").write_bytes(raw);warm.require_exact_source(green/"AWM.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWM"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AWMRepair"+str(i+1))
            require(warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":max(0,len(transitions)-1),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r2.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    rec=checkpoint_r1(root,pack,group,raw)
    new=exact_r2(raw,rec,pack)
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==15,"exact declaration inventory differs")
    static_preflight(root,new)
    print("CODEAI_AWM_R2_HOST_REGRESSION PASS: exact R1 archive, full terminal observation, explicit subtype tsum proof and unused simp repair, unchanged contract; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_awm
    raise SystemExit(warm.main())
