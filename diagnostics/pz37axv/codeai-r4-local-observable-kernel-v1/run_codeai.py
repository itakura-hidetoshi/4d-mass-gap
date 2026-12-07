#!/usr/bin/env python3
"""Observation-bound AXV repair search; strict full-source MCP gate before direct Lean."""
import hashlib,json,os,sys,time
from pathlib import Path
ROOT=Path.cwd().resolve()
R14=ROOT/"diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py"
raw=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=raw.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
assert src.count(r"(p4Q2PZ37AVL_\w+)")==1
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37AXV_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"AXVNativeR4"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AXV"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("AXV_REQUIRED_AXIOMS",{})
            require(coverage.get("complete") is True and coverage.get("terminal") is True and coverage.get("accounted_declarations")==31 and not coverage.get("all_diagnostics"),"MCP strict complete diagnostic gate")
            observed_rows={r["name"]:r["axioms"] for r in coverage["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(len(observed_rows)==31 and all(observed_rows.get(k)==v for k,v in required.items()),"MCP exact prior axiom gate")
            rec["mcp_gate"]="SUCCESS"
''',1)
compiled=compile(src,str(R14),"exec")
if "--host-regression" in sys.argv:
    pack=json.loads(Path(os.environ["PACK"]).read_text())
    group=pack["groups"][0]
    entry=group["candidates"][0]
    candidate=(ROOT/entry["path"]).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="e1801ae56eeea1fdc3eecbdecd7695fde73a043c"
    assert len(candidate.splitlines())==368 and len(group["declarations"])==31
    print("AXV_R4_HOST_REGRESSION_SUCCESS: bounded adapter anchors, transformed Python syntax, candidate and inventory; not Lean certification.",flush=True)
    raise SystemExit(0)
exec(compiled,globals())



def evaluate_axv(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    group,entries=groups["AXV"]
    require(len(entries)==1 and entries[0][0]["id"]=="AXVR4Seed","exact seed required")
    _,seed=entries[0]
    receipt=json.loads(os.environ["AXU_CACHE_RECEIPT"])
    expect=cfg["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"baseline receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    prior=json.loads((output/"prior-r3-terminal.json").read_text())
    require(prior["status"]=="SUCCESS" and prior["source_blob"]==warm.blob(seed) and prior["source_sha256"]==sha(seed),"prior observation binding")
    required=dict(prior["good_axioms"])
    require(len(required)==25,"R3 axiom inventory")
    records=[]; transitions=[]; obstructions=[]; winners={}; queue=[]; seen={sha(seed)}; queued=set(); reason=None
    globals()["AXV_REQUIRED_AXIOMS"]=dict(required)
    seedpath=root/"codeai_candidates"/"AXVNativeR4"/"ObservedSeed"/"Candidate.lean"
    seedpath.parent.mkdir(parents=True,exist_ok=False);seedpath.write_bytes(seed)
    def persist():
        warm.write_json(output/"internal-transitions.json",transitions)
        warm.write_json(output/"internal-obstructions.json",obstructions)
        warm.write_json(output/"internal-candidate-records.json",records)
    def room():
        return len(records)<cfg["max_candidate_evaluations"] and time.monotonic()<client.codeai_deadline and client.calls<client.codeai_mcp_limit
    def fail(stage,exc,raw):
        obstructions.append({"stage":stage,"source_sha256":sha(raw),"reason":type(exc).__name__+": "+str(exc)[:2000]})
        persist()
    def admit(raw,rule,origin,probes,priority=1):
        try:
            patched=patch_source(raw.decode(),rule,max_changed_lines=12).encode()
            require(warm.source_contract(patched.decode())==warm.source_contract(seed.decode()),"target contract changed")
            require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",patched.decode()),"forbidden construct")
            key=sha(patched)
            if key in seen or key in queued: return
            queued.add(key)
            queue.append((priority,patched,{"origin":origin,"prior_sha256":sha(raw),"new_sha256":key,"new_blob":warm.blob(patched),"patch":rule,"probe_receipts":probes,"candidate_only":True}))
            queue.sort(key=lambda x:x[0])
        except Exception as exc:
            fail("patch_admission",exc,raw)
    def rule(raw,old,new,why):
        return {"expected_sha256":sha(raw),"old_text":old,"new_text":new,"reason":why}
    def zero(item):
        return isinstance(item,dict) and item.get("timed_out") is False and item.get("goals")==[] and isinstance(item.get("diagnostics"),list) and not any(d.get("severity") in ("error","warning") for d in item["diagnostics"] if isinstance(d,dict))
    def propose(rec,path,raw,label):
        require_full_failure_observation(rec)
        out=output/"internal-repair"/label;out.mkdir(parents=True,exist_ok=False)
        errors=complete_errors(rec,raw)
        require(errors,"HOLD no concrete diagnostic")
        warm.write_json(out/"source-bound-errors.json",{"source_sha256":sha(raw),"errors":errors})
        rel=str(path.relative_to(root))
        # An actual observed integral_map mismatch is structural, not a failed tactic.
        # The alternatives are authored diagnostic rules; only Lean can certify them.
        old="    rw [← hm.map_eq]\n    exact integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable\n"
        if any("Type mismatch" in x.get("message","") and "integral_map" in x["message"] and "Measure.map" in x["message"] for x in errors) and raw.decode().count(old)==1:
            line=raw.decode()[:raw.decode().index(old)].count("\n")+1
            tactic="simpa only [hm.map_eq] using (integral_map (μ := Measure.prod H H) (f := f) hm.measurable.aemeasurable hf.aestronglyMeasurable)"
            variants=[
                ("    "+tactic+"\n",tactic),
                ("    have hmapped := integral_map (μ := Measure.prod H H) (f := f) hm.measurable.aemeasurable hf.aestronglyMeasurable\n    rw [hm.map_eq] at hmapped\n    exact hmapped\n",None),
                ("    conv_lhs => rw [← hm.map_eq]\n    exact integral_map (μ := Measure.prod H H) (f := f) hm.measurable.aemeasurable hf.aestronglyMeasurable\n",None)
            ]
            successful=set(); probe_refs=[]
            try:
                goal=query(client,"lean_goal",{"file_path":rel,"line":line},out/"structural-goal.json")
                trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,"snippets":[tactic]},out/"structural-trials.json")
                warm.require_exact_source(path,sha(raw))
                successful={x["snippet"] for x in trials.get("items",[]) if zero(x)}
                probe_refs=[str((out/"structural-goal.json").relative_to(output)),str((out/"structural-trials.json").relative_to(output))]
            except Exception as exc:
                fail("structural_probe",exc,raw)
            for new,snippet in variants:
                ok=snippet is not None and snippet in successful
                admit(raw,rule(raw,old,new,"Bind integral_map first and rewrite only its pushforward measure; actual over-broad measure rewrite diagnostic"),"structural_mcp_zero_goal" if ok else "structural_diagnostic_hypothesis",probe_refs,0 if ok else 1)
            if queue: return
        # Try the fixed native provider, but its obstruction does not terminate the search.
        try:
            native_dir=out/"native";native_dir.mkdir()
            patched,repair=native_proof_repair(client,rec,path,raw,native_dir)
            admit(raw,repair["patch"],"pinned_native_proof_repair",[str((native_dir/"repair-transition.json").relative_to(output))],0)
        except Exception as exc:
            fail("pinned_native_provider",exc,raw)
        if not room(): return
        # A bounded portfolio over every directly observed diagnostic, not just the first.
        positions=[]
        for err in errors:
            line=choose_tactic_line(raw.decode(),err.get("line"))
            if isinstance(line,int) and line>0 and line not in positions: positions.append(line)
        for line in positions:
            if not room(): break
            local=out/("line-"+str(line));local.mkdir(exist_ok=False)
            try:
                goal=query(client,"lean_goal",{"file_path":rel,"line":line},local/"goal.json")
                tactics=["assumption","simp","aesop","rfl","simpa","simp_all","omega","ring","linarith","exact?"]
                trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,"snippets":tactics},local/"trials.json")
                warm.require_exact_source(path,sha(raw))
                oldline=raw.decode().splitlines(keepends=True)[line-1]
                indent=re.match(r"^ +",oldline)
                if not indent or not oldline.endswith("\n"): continue
                for item in trials.get("items",[]):
                    if zero(item) and item.get("snippet") in tactics:
                        admit(raw,rule(raw,oldline,indent.group(0)+item["snippet"]+"\n","Actual MCP trial with no residual goals or errors"),"extended_mcp_zero_goal",[str((local/"trials.json").relative_to(output))],0)
            except Exception as exc:
                fail("extended_mcp_probe",exc,raw)
    print("AXV_CODEAI_REPAIR_SEARCH "+json.dumps({"prior_complete_failed_source":sha(seed),"max_candidate_evaluations":cfg["max_candidate_evaluations"],"max_mcp_calls":cfg["max_mcp_calls"],"strict_mcp_before_direct":True,"preserved":len(required)}),flush=True)
    try:
        propose(prior["receipt"],seedpath,seed,"R3-observed")
        while queue and room():
            _,raw,transition=queue.pop(0)
            key=sha(raw);queued.discard(key)
            if key in seen: continue
            seen.add(key)
            cid="AXVR4A"+str(len(records)+1)
            transition["candidate"]=cid;transitions.append(transition);persist()
            globals()["AXV_REQUIRED_AXIOMS"]=dict(required)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AXV"/cid,cid)
            records.append(rec);persist()
            cov=rec.get("full_source_evaluation")
            require(isinstance(cov,dict) and cov.get("complete") is True and cov.get("source_sha256")==key,"HOLD incomplete full-source observation")
            good={x["name"]:x["axioms"] for x in cov["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            if not all(good.get(n)==a for n,a in required.items()):
                fail("prior_axiom_regression",ValueError("candidate rejected; continue alternate branch"),raw)
                continue
            required.update(good)
            warm.write_json(output/"observed-axiom-preservation.json",{"candidate":cid,"source_sha256":key,"matched":len(required),"axioms":required})
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==cfg["internal_gate_order"][:2] and rec["mcp_gate"]=="SUCCESS" and rec["direct_gate"]=="SUCCESS","ordered strict gate")
                for gate in ("full_source_evaluation","direct_full_source_evaluation"):
                    ax={x["name"]:x["axioms"] for x in rec[gate]["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
                    require(len(ax)==31 and all(ax.get(n)==a for n,a in required.items()),"full exact axiom preservation")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AXV.lean").write_bytes(raw);warm.require_exact_source(green/"AXV.lean",key)
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                winners["AXV"]=key
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"blob":rec["blob"],"sha256":key,"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                break
            require_full_failure_observation(rec)
            if room():
                try: propose(rec,path,raw,cid)
                except Exception as exc: fail("candidate_regeneration",exc,raw)
        if not winners: reason="HOLD: bounded repair routes exhausted" if not queue else "HOLD: evaluation budget exhausted"
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        fail("search",exc,seed)
    if reason: warm.write_json(output/"internal-obstruction.json",{"reason":reason,"remaining_candidates":len(queue),"obstructions":obstructions})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"internal_repair_transitions":transitions,"internal_loop_obstruction":reason,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_axv
raise SystemExit(warm.main())
