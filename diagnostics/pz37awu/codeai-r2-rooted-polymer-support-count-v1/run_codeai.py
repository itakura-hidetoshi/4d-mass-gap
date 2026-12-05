#!/usr/bin/env python3
"""AWU native structured generation with full-source MCP-first feedback."""
import hashlib
import json
import re
from pathlib import Path
from types import SimpleNamespace
P=Path("diagnostics/pz37awu/codeai-r2-rooted-polymer-support-count-v1")
R14=Path("diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py")
old=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(old)).encode()+b"\0"+old).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=old.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
# Reuse the observed R14 full-source gate without changing its semantics.
assert src.count('(p4Q2PZ37AVL_\\w+)')==1
src=src.replace('(p4Q2PZ37AVL_\\w+)','(p4Q2PZ37AWU_\\w+)',1)
src=src.replace('"AVLNativeR14"/cid','"AWUNativeR2"/cid').replace('rec={"group":"AVL"','rec={"group":"AWU"')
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
native=replace_one(native,'Repair the exact observed CodeAI generator obstruction, not the mathematical target. ','Construct exact genuine compatible rooted polymer support count from authored proof recipes, or repair exact observed failures. Preserve every statement. ')
native=replace_one(native,'The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. ','For initial construction use the supplied immutable recipe. For repair use all terminal diagnostics and real MCP trials. ')
native=native.replace("Preserve original shared-channel projectors and genuine quotient edge 1--5","Preserve the actual AWQ polymer predicate and certified AWT physical neighbors. Construct covering walks by inserting a two-step detour at a visited vertex, obtain a frontier from actual connectedness, grow the visited set by one, count finite walk choices by twenty per step, and bound the image covering every genuine rooted support of size k by 400^(k-1). No cluster convergence is assumed.").replace("Resolve matrix type elaboration using certified AVK functions and real internal observations","Use certified AWT neighbor membership and degree, AWQ closed transfer, genuine AWN support and adjacency, finite set and list induction, strong induction on missing support, cardinal image and biUnion bounds, and exact local proof observations").replace("AVK canonical cache is independently certified","AWT canonical cache is independently certified").replace("Actual generator input and terminal failing-phase diagnostics are hash-bound","Actual source and any terminal diagnostics are hash-bound").replace("Helper edit is restricted to the observed diagnostic line","Repair is restricted to exact proof bodies; initial recipes preserve declarations")
native=native.replace("PZ37AVL-R14-generator-repair","PZ37AWU-R2-repair").replace("r9-generator-from-mcp-observation","r2-native-unused-simp-repair").replace("avl-r9-generator-","awu-r2-").replace("AVL-"+'"','AWU-'+ '"').replace("AVL:actual-AVI-AVK-edge15","AWU:genuine-rooted-polymer-support-count").replace("AVL:exact-generator-diagnostic","AWU:exact-source-feedback").replace("AVK:exact-synthesis-index","AWN:actual-worldsheet-components").replace("avl-r14-feedback","awu-r2-feedback").replace("avl-"+'"','avv-'+ '"').replace("observed_generator_repair","typed_recipe_feedback")
native=replace_one(native,'"actual_error":chosen["rule"]["error"],"observation_origin":chosen["rule"]["error"]["origin"],','"actual_error":chosen["rule"]["error"],"all_observed_errors":errors,\n             "covered_slots":chosen["rule"].get("covered_slots"),"input_kind":failure.stage,\n             "observation_origin":("authored_recipe" if failure.stage=="initial" else chosen["rule"]["error"]["origin"]),')
# Bind exactly the fixed 19-path canonical source observation inventory.
native=replace_one(native,'"maximum_observed_paths":12,','"maximum_observed_paths":19,')
native=replace_one(native,'    op=obs.seal({','    require(len(native_files)==19 and set(native_files)==set(pack["baseline_blobs"]), "exact AWU observation inventory differs")\n    op=obs.seal({')
native=replace_one(native,'"maximum_repository_snapshot_bytes":262144,','"maximum_repository_snapshot_bytes":cfg["snapshot_budget"]["exact_bytes"],')
native=replace_one(native,'"maximum_intent_bytes":262144,','"maximum_intent_bytes":len(intent_text.encode("utf-8")),')
native=replace_one(native,'    sp=synth.seal({','    require_snapshot_budget(root,pack,native_files)\n    require(len(intent_text.encode("utf-8"))<=1048576,"HOLD_INTENT_BUDGET")\n    sp=synth.seal({')
src=src[:start]+native+src[end:]
src=replace_one(src,'(?:def|theorem|abbrev) (p4Q2PZ37AWU_', '(?:structure|inductive|def|theorem|abbrev) (p4Q2PZ37AWU_')
def require_snapshot_budget(root,pack,native_files):
    b=pack["codeai_repair"]["snapshot_budget"]
    require(set(native_files)==set(pack["baseline_blobs"]) and len(native_files)==b["path_count"],"snapshot paths differ")
    require(all(warm.blob(v.encode())==pack["baseline_blobs"][k] for k,v in native_files.items()),"snapshot blob differs")
    size=len(json.dumps(native_files,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode("utf-8"))
    require(size==b["exact_bytes"] and 0<size<=1048576,"snapshot budget differs")
    print("CODEAI_AWU_EXACT_SNAPSHOT_BYTES",size,flush=True)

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
    with tempfile.TemporaryDirectory(prefix="awu-static-",dir=root/"diagnostics") as temp:
        path=Path(temp)/"Candidate.lean"
        path.write_bytes(raw)
        for script in ("audit_lean_source_integrity.py","audit_changed_lean_preflight.py"):
            subprocess.run([sys.executable,str(root/"scripts"/script),str(path.relative_to(root))],cwd=root,check=True)
        require(path.read_bytes()==raw,"preflight changed source")
    print("CODEAI_AWU_EXACT_STATIC_PREFLIGHT_SUCCESS "+sha(raw),flush=True)

def verify_prior(root, pack, output):
    import zipfile
    cfg=pack["codeai_repair"]["prior_failure"]
    path=Path(os.environ["RUNNER_TEMP"])/"awu-r1-failure.zip"
    raw_zip=path.read_bytes()
    require(len(raw_zip)==cfg["zip_bytes"] and sha(raw_zip)==cfg["zip_sha256"], "prior failure ZIP differs")
    with zipfile.ZipFile(path) as z:
        require(len(z.namelist())==len(set(z.namelist())) and z.testzip() is None, "prior ZIP inventory/CRC differs")
        old=z.read("AWU/AWUR1/Candidate.lean")
        raw_mcp=z.read("AWU/AWUR1/mcp-observation-1.json")
        receipt_bytes=z.read("AWU/AWUR1/receipt.json")
        rec=json.loads(receipt_bytes)
        full=json.loads(z.read("AWU/AWUR1/full-source-evaluation.json"))
        summary=json.loads(z.read("summary.json"))
        require(old==z.read("initial-synthesis/GeneratedHelper.lean.txt"), "prior source copies differ")
        require(sha(old)==cfg["source_sha256"] and warm.blob(old)==cfg["candidate_blob"],"prior source hash differs")
        require(sha(raw_mcp)==cfg["mcp_sha256"] and sha(receipt_bytes)==cfg["receipt_sha256"],"prior response or receipt hash differs")
        require(summary["records"]==[rec] and rec["full_source_evaluation"]==full,"prior evaluation copies differ")
        require(summary["head"]==cfg["head"] and summary["baseline_commit"]==pack["baseline_commit"] and rec["source_head"]==cfg["head"],"prior lineage differs")
        require(rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["sha256"]==sha(old),"prior gate differs")
        require(full["complete"] and full["terminal"] and not full["partial"] and full["observed_scope"]==[1,cfg["source_lines"]] and full["accounted_declarations"]==cfg["declarations"],"prior source coverage differs")
        mcp=json.loads(raw_mcp)["result"]
        parsed=json.loads(mcp["content"][0]["text"])
        require(parsed==mcp["structuredContent"]["result"] and parsed["success"] and not parsed["partial"] and not parsed["timed_out"],"prior raw MCP differs")
        warnings=[d for d in parsed["items"] if d["severity"]=="warning"]
        require(not any(d["severity"]=="error" for d in parsed["items"]),"prior mathematical error")
        require([(d["line"],d["column"],d["message"].splitlines()[1].strip()) for d in warnings]==[(d["line"],d["column"],d["arg"]) for d in cfg["warnings"]],"prior warnings differ")
        amap={}
        for d in parsed["items"]:
            if d["severity"]=="info":
                m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",d["message"])
                require(m is not None,"prior audit message differs")
                require(m[1] not in amap,"duplicate prior audit")
                amap[m[1]]=sorted(x.strip() for x in m[2].split(","))
        require(set(amap)==set(pack["groups"][0]["declarations"]) and all(v==["Classical.choice","Quot.sound","propext"] for v in amap.values()),"prior axiom inventory differs")
        require(amap=={x["name"]:x["axioms"] for x in full["rows"]},"prior audit and coverage differ")
        require(len(full["all_diagnostics"])==3 and all(d["severity"]=="warning" for d in full["all_diagnostics"]),"prior diagnostic inventory differs")
        selection=json.loads(z.read("internal-repair/R1/repair-selection.json"))
        require(selection["edits"]=={} and [x["line"] for x in selection["unresolved"]]==[71,77],"prior repair barrier differs")
        warm.write_json(output/"prior-r1-verification.json",{"fixed":cfg,"raw_mcp_text_matches_structured":True,"crc_ok":True,"source_coverage":full["observed_scope"],"axioms":amap,"warnings":warnings,"old_candidate_replayed":False,"repair_selection":selection})
    return old,rec

def exact_unused_simp_edit(failure, ds):
    require_full_failure_observation(failure.record)
    require(ds and all(d.get("severity")=="warning" and d.get("message","").startswith("This simp argument is unused:") for d in ds),"not pure unused simp arguments")
    groups={}
    lines=failure.raw.decode().splitlines(keepends=True)
    cov=failure.record["direct_full_source_evaluation"] if failure.record["failure_stage"]=="direct_lean" else failure.record["full_source_evaluation"]
    for d in ds:
        no=d["line"]
        arg=d["message"].splitlines()[1].strip()
        require(0<no<=len(lines) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*",arg),"non-simple simp warning")
        groups.setdefault(no,set()).add(arg)
    names=[]
    changes=[]
    for no,args in sorted(groups.items()):
        line=lines[no-1]
        m=re.fullmatch(r"( +simp \[)([A-Za-z0-9_'., ]+)(\]\n)",line)
        require(m is not None,"simp argument edit not bounded")
        old_args=[a.strip() for a in m[2].split(",")]
        require(len(old_args)==len(set(old_args)) and args<=set(old_args),"simp arguments differ")
        remaining=[a for a in old_args if a not in args]
        require(remaining,"refuse to remove entire argument list")
        rows=[row for row in cov["rows"] if row["declaration_line"]<=no<=row["end_line"]]
        require(len(rows)==1,"warning declaration scope differs")
        names.append(rows[0]["name"])
        lines[no-1]=m[1]+", ".join(remaining)+m[3]
        changes.append({"line":no,"removed":sorted(args),"old":line,"new":lines[no-1]})
    new="".join(lines)
    require(warm.source_contract(new)==warm.source_contract(failure.raw.decode()),"warning repair changes statements")
    warm.write_json(failure.output/"unused-simp-normalization.json",{"diagnostics":ds,"changes":changes,"source_sha256":sha(failure.raw),"result_sha256":sha(new)})
    return {"old_text":failure.raw.decode(),"new_text":new,"rule":"exact_observed_unused_simp_args","error":ds[0],"covered_slots":names,"expected_helper_sha256":sha(failure.raw),"observed_source_sha256":sha(failure.raw)}

def diagnostic_helper_edit(failure):
    if failure.stage!="initial":
        require_full_failure_observation(failure.record)
        ds=complete_errors(failure.record,failure.raw)
        if ds and all(d.get("severity")=="warning" and d.get("message","").startswith("This simp argument is unused:") for d in ds):
            return exact_unused_simp_edit(failure, ds)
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

def evaluate_awu(root,output,pack,groups,client):
    start=time.monotonic();cfg=pack["codeai_repair"];group,entries=groups["AWU"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[];transitions=[];winners={};seen=set();reason=None
    try:
        expected=cfg["baseline_ci"]
        observed=json.loads(os.environ["AWU_CACHE_RECEIPT"])
        require(expected["required_conclusion"]=="success" and expected["cache_requires_runtime_success"] is True,"runtime gate requirement differs")
        require(all(observed[k]==expected[k] for k in ("run_id","head_sha","job_id")) and observed["head_sha"]==pack["baseline_commit"] and observed["conclusion"]=="success","exact runtime baseline receipt differs")
        require(isinstance(observed["artifact_id"],int) and observed["artifact_id"]>0 and re.fullmatch(r"sha256:[0-9a-f]{64}",observed["artifact_digest"]),"runtime artifact metadata missing")
        if expected["artifact_id_at_submission"] is not None:
            require(observed["artifact_id"]==expected["artifact_id_at_submission"] and observed["artifact_digest"]==expected["artifact_digest_at_submission"],"published receipt changed")
        warm.write_json(output/"baseline-cache-receipt.json",{"submission":expected,"runtime":observed})
        cfg["baseline_ci"]={**expected,**observed}
        require(len(entries)==1,"candidate inventory differs")
        template=entries[0][1]
        prior,prior_rec=verify_prior(root,pack,output)
        out=output/"initial-synthesis";out.mkdir(exist_ok=False)
        context=SimpleNamespace(stage="observed_full_source_repair",record=prior_rec,raw=prior,helper=prior,root=root,pack=pack,output=out)
        raw,receipt=native_helper_repair(root,pack,context,out,"AWUR2PriorWarningRepair")
        require(sha(raw)==cfg["prior_failure"]["expected_r2_sha256"],"R2 exact normalized source differs")
        require(raw.decode()==assemble(root,pack,template),"native initial emission differs")
        require(warm.blob(raw)==cfg["expected_candidate_blob"],"exact AWU authored candidate differs")
        transitions.append(receipt)
        for i in range(cfg["max_internal_rounds"]+1):
            require(sha(raw) not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(sha(raw))
            static_preflight(root,raw)
            cid="AWUR"+str(i+2)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AWU"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AWU.lean").write_bytes(raw);warm.require_exact_source(green/"AWU.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AWU"]=rec["sha256"];break
            require_full_failure_observation(rec)
            require(i<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            out=output/"internal-repair"/("R"+str(i+1));out.mkdir(parents=True,exist_ok=False)
            failure=SimpleNamespace(stage="observed_full_source_repair",record=rec,raw=raw,helper=raw,path=path,client=client,output=out,root=root,pack=pack)
            raw,receipt=native_helper_repair(root,pack,failure,out,"AWURepair"+str(i+1))
            require(warm.source_contract(raw.decode())==warm.source_contract(template.decode()),"repair changed target")
            transitions.append(receipt);warm.write_json(output/"internal-transitions.json",transitions)
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host():
    root=Path.cwd();pack=json.loads((P/"pack-r2.json").read_text());group=pack["groups"][0]
    raw=(root/pack["codeai_repair"]["candidate_path"]).read_bytes()
    new=assemble(root,pack,raw).encode()
    coverage=source_evaluation_inventory(new,group["declarations"],[],[],False,"fixture_only")
    require(not coverage["complete"] and coverage["accounted_declarations"]==0,"partial fixture admitted")
    require(sha(raw)!=sha(new) and len(group["declarations"])==14,"exact declaration inventory differs")
    static_preflight(root,new)
    print("CODEAI_AWU_HOST_REGRESSION PASS: recipe, target contract, exact static audit, audit inventory and partial barrier; not Lean certification.",flush=True)

if "--host-regression" in sys.argv:
    host()
else:
    warm.evaluate=evaluate_awu
    raise SystemExit(warm.main())
