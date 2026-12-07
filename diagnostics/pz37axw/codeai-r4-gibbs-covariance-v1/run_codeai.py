#!/usr/bin/env python3
"""Observation-bound AXW repair search; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37AXW_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"AXWNativeR4"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AXW"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("AXW_REQUIRED_AXIOMS",{})
            require(coverage.get("complete") is True and coverage.get("terminal") is True and coverage.get("accounted_declarations")==20 and not coverage.get("all_diagnostics"),"MCP strict complete diagnostic gate")
            observed_rows={r["name"]:r["axioms"] for r in coverage["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(len(observed_rows)==20 and all(observed_rows.get(k)==v for k,v in required.items()),"MCP exact prior axiom gate")
            rec["mcp_gate"]="SUCCESS"
''',1)
compiled=compile(src,str(R14),"exec")
if "--host-regression" in sys.argv:
    pack=json.loads(Path(os.environ["PACK"]).read_text())
    group=pack["groups"][0]
    entry=group["candidates"][0]
    candidate=(ROOT/entry["path"]).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="ceb830215784db731637aa7e907bec35bb4bbdd3"
    assert len(candidate.splitlines())==347 and len(group["declarations"])==20
    print("AXW_R4_HOST_REGRESSION_SUCCESS: bounded adapter anchors, transformed Python syntax, candidate and inventory; not Lean certification.",flush=True)
    raise SystemExit(0)
exec(compiled,globals())




def evaluate_axw(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    group,entries=groups["AXW"]
    require(len(entries)==1 and entries[0][0]["id"]=="AXWR4Seed","exact seed required")
    _,seed=entries[0]
    receipt=json.loads(os.environ["AXV_CACHE_RECEIPT"])
    expect=cfg["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"baseline receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    prior=json.loads((output/"prior-r1-terminal.json").read_text())
    require(prior["status"]=="SUCCESS" and prior["new_blob"]==warm.blob(seed) and prior["new_sha256"]==sha(seed),"prior replay binding")
    prior2=json.loads((output/"prior-r2-terminal.json").read_text())
    require(prior2["status"]=="SUCCESS" and prior2["source_blob"]==warm.blob(seed) and prior2["source_sha256"]==sha(seed),"R2 terminal binding")
    require(len(prior2["good_axioms"])==17 and all(prior2["good_axioms"].get(k)==v for k,v in prior["preserve_axioms"].items()),"prior axiom preservation")
    prior3=json.loads((output/"prior-r3-terminal.json").read_text())
    require(prior3["status"]=="SUCCESS" and len(prior3["preserve_axioms"])==20 and len(prior3["records"])==3 and all(prior3["preserve_axioms"].get(k)==v for k,v in prior2["good_axioms"].items()),"R3 terminal lineage")
    required=dict(prior3["preserve_axioms"]);records=[];transitions=[];obstructions=[];winners={};queue=[];seen={sha(seed),*prior3["source_hashes"]};queued=set();reason=None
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
            queued.add(key);queue.append((priority,patched,{"origin":origin,"prior_sha256":sha(raw),"new_sha256":key,"new_blob":warm.blob(patched),"patch":rule,"probe_receipts":probes,"candidate_only":True}))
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
        cov=rec["direct_full_source_evaluation"] if rec.get("failure_stage")=="direct_lean" else rec["full_source_evaluation"]
        require(cov["complete"] and cov["terminal"] and cov["source_sha256"]==sha(raw) and cov["accounted_declarations"]==20 and cov["observed_scope"]==[1,len(raw.splitlines())],"whole-source repair admission")
        # Review and preserve all rows before generating any edit; distinguish
        # direct diagnostic, downstream axiom obstruction, clean, and unobserved.
        classifications={}
        for row in cov["rows"]:
            own=row["diagnostics"]
            status=row["status"]
            cls=("direct" if any(d["severity"]=="error" for d in own) else
                 "warning" if any(d["severity"]=="warning" for d in own) else
                 "clean" if status=="AXIOM_OBSERVED_STANDARD_ONLY" else
                 "dependency_obstruction" if status=="AXIOM_OBSTRUCTION" else "unobserved")
            classifications[row["name"]]=cls
        require(len(classifications)==20 and "unobserved" not in classifications.values(),"unobserved declaration cannot authorize repair")
        errors=list(cov["all_diagnostics"])
        require(errors,"HOLD no concrete diagnostic")
        warm.write_json(out/"whole-source-repair-plan.json",{"source_sha256":sha(raw),"scope":cov["observed_scope"],"rows":cov["rows"],"classifications":classifications,"all_diagnostics":errors,"protected_axioms":required,"repair_order":"all rows classified before generation","source_contract_preserved":True})
        warm.write_json(out/"source-bound-errors.json",{"source_sha256":sha(raw),"errors":errors})
        rel=str(path.relative_to(root))
        warning_rule=pack["prior_r3_terminal"]["repair"]
        if sha(raw) in prior3["source_hashes"]:
            require(list(classifications.values()).count("clean")==19 and classifications.get(warning_rule["warning_decl"])=="warning","R3 whole-source warning classification")
            require(len(errors)==2 and all(d["severity"]=="warning" for d in errors) and sorted(d["message"].splitlines()[0] for d in errors)==sorted(warning_rule["messages"]),"exact R3 warning pair")
            require(raw.decode().count(warning_rule["old"])==1,"exact complete field_simp span")
            require(all(raw.decode().splitlines(keepends=True)[d["line"]-1]==warning_rule["old"] for d in errors),"warning location differs")
            admit(raw,rule(raw,warning_rule["old"],warning_rule["new"],warning_rule["reason"]),"whole_source_unreachable_tactic_removal",["internal-repair/"+label+"/whole-source-repair-plan.json"],0)
            return
        # Never patch a line merely because a nearby tactic probe closed a goal.
        # The patch must address an actual directly reported diagnostic and a complete single-line tactic.
        if not room(): return
        # Use every directly observed diagnostic, not just the first. Collect typed
        # contexts and attempt distinct proof routes. A failed provider is not a
        # mathematical contradiction and does not discard the remaining routes.
        positions=[]
        for err in errors:
            line=err.get("line")
            if type(line) is int and 1<=line<=len(raw.decode().splitlines()) and line not in positions: positions.append(line)
        for line in positions:
            if not room(): break
            local=out/("line-"+str(line));local.mkdir(exist_ok=False)
            oldline=raw.decode().splitlines(keepends=True)[line-1]
            stripped=oldline.strip()
            if not re.match(r"^(?:simp|simpa|rw|exact|apply|rfl|aesop|ring|linarith|omega|positivity|assumption|fun_prop)\b",stripped) or stripped.endswith((",",":= by","=>")) or any(stripped.count(a)!=stripped.count(b) for a,b in [("(",")"),("[","]"),("{","}")]):
                fail("requires_structural_or_typed_repair",ValueError("not a complete diagnostic-local tactic span"),raw)
                continue
            try:
                goal=query(client,"lean_goal",{"file_path":rel,"line":line},local/"goal.json")
                tactics=["assumption","simp","aesop","rfl","simpa","simp_all","omega","ring","linarith","exact?","positivity","fun_prop","first | rfl | assumption | exact?"]
                trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,"snippets":tactics},local/"trials.json")
                warm.require_exact_source(path,sha(raw))
                oldline=raw.decode().splitlines(keepends=True)[line-1]
                indent=re.match(r"^ +",oldline)
                if not indent or not oldline.endswith("\n"): continue
                for item in trials.get("items",[]):
                    if zero(item) and item.get("snippet") in tactics:
                        admit(raw,rule(raw,oldline,indent.group(0)+item["snippet"]+"\n","Actual MCP trial with no residual goals or diagnostics"),"extended_mcp_zero_goal",[str((local/"trials.json").relative_to(output))],0)
                # A redundant simp argument or prematurely closed goal can be
                # structurally repaired only from the matching actual diagnostic.
                for err in errors:
                    if err.get("line")!=line: continue
                    msg=err.get("message","")
                    if "no goals to be solved" in msg.lower() and oldline.strip() in ["rfl","ring","simp","assumption"]:
                        admit(raw,rule(raw,oldline,"\n","Remove exactly the tactic reported after goal closure"),"diagnostic_structural_hypothesis",[],1)
                    if "This simp argument is unused:" in msg:
                        name=msg.split("This simp argument is unused:",1)[1].split("\n",2)[1].strip()
                        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*",name):
                            new=oldline.replace(","+name,"").replace(", "+name,"").replace(name+", ","").replace(name+",","")
                            if new!=oldline:
                                admit(raw,rule(raw,oldline,new,"Remove only the argument identified by the actual unused-simp diagnostic"),"diagnostic_structural_hypothesis",[],1)
            except Exception as exc:
                fail("extended_mcp_probe",exc,raw)
    print("AXW_CODEAI_REPAIR_SEARCH "+json.dumps({"seed":sha(seed),"max_candidate_evaluations":cfg["max_candidate_evaluations"],"max_mcp_calls":cfg["max_mcp_calls"],"strict_mcp_before_direct":True}),flush=True)
    try:
        # R3 has three complete terminal observations. No failed source replay.
        for observed in prior3["records"]:
            cid=observed["candidate"]
            raw=(output/"prior-r3-sources"/(cid+".lean.txt")).read_bytes()
            require(sha(raw)==observed["sha256"] and warm.blob(raw)==observed["blob"],"R3 recalled bytes differ")
            require(warm.source_contract(raw.decode())==warm.source_contract(seed.decode()),"R3 theorem contract differs")
            seedpath=root/"codeai_candidates"/"AXWNativeR4"/("Observed-"+cid)/"Candidate.lean"
            seedpath.parent.mkdir(parents=True,exist_ok=False);seedpath.write_bytes(raw)
            propose(observed,seedpath,raw,cid+"-observed")
        while queue and room():
            _,raw,transition=queue.pop(0)
            key=sha(raw);queued.discard(key)
            if key in seen: continue
            seen.add(key)
            cid="AXWR4A"+str(len(records))
            transition["candidate"]=cid;transitions.append(transition);persist()
            globals()["AXW_REQUIRED_AXIOMS"]=dict(required)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AXW"/cid,cid)
            records.append(rec);persist()
            cov=rec.get("full_source_evaluation")
            require(isinstance(cov,dict) and cov.get("complete") is True and cov.get("source_sha256")==key,"HOLD incomplete full-source observation")
            good={x["name"]:x["axioms"] for x in cov["rows"] if x["status"] in ("AXIOM_OBSERVED_STANDARD_ONLY","DIAGNOSTIC_PRESENT") and x["axioms"] is not None and set(x["axioms"])<={"Classical.choice","Quot.sound","propext"}}
            if not all(good.get(n)==a for n,a in required.items()):
                fail("prior_axiom_regression",ValueError("candidate rejected; continue alternate branch"),raw)
                continue
            required.update(good)
            warm.write_json(output/"observed-axiom-preservation.json",{"candidate":cid,"source_sha256":key,"matched":len(required),"axioms":required})
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==cfg["internal_gate_order"][:2] and rec["mcp_gate"]=="SUCCESS" and rec["direct_gate"]=="SUCCESS","ordered strict gate")
                for gate in ("full_source_evaluation","direct_full_source_evaluation"):
                    ax={x["name"]:x["axioms"] for x in rec[gate]["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
                    require(len(ax)==20 and all(ax.get(n)==a for n,a in required.items()),"full exact axiom preservation")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AXW.lean").write_bytes(raw);warm.require_exact_source(green/"AXW.lean",key)
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                winners["AXW"]=key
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

warm.evaluate=evaluate_axw
raise SystemExit(warm.main())
