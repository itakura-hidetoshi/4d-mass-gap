#!/usr/bin/env python3
"""Exact authored AXU R4 observation-bound runtime candidate generation; inherited full-source MCP-first gate."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37AXU_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"AXUNativeR4"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AXU"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
compiled=compile(src,str(R14),"exec")
if "--host-regression" in sys.argv:
    pack=json.loads(Path(os.environ["PACK"]).read_text())
    group=pack["groups"][0]
    entry=group["candidates"][0]
    candidate=(ROOT/entry["path"]).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="b1c4f942ad8a3da72350c6ed5f400a47c156612c"
    assert len(candidate.splitlines())==561 and len(group["declarations"])==42
    print("AXU_R4_HOST_REGRESSION_SUCCESS: bounded adapter anchors, transformed Python syntax, candidate and inventory; not Lean certification.",flush=True)
    raise SystemExit(0)
exec(compiled,globals())


def evaluate_axu(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    records=[]; transitions=[]; winners={}; reason=None; seen=set()
    group,entries=groups["AXU"]
    require(len(entries)==1 and entries[0][0]["id"]=="AXUR4Seed","exact seed required")
    entry,seed=entries[0]
    receipt=json.loads(os.environ["AXT_CACHE_RECEIPT"])
    expect=cfg["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"baseline receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    prior=json.loads((output/"prior-r3-terminal.json").read_text())
    p1=json.loads((output/"prior-r1-terminal-failure.json").read_text())
    require(prior["status"]=="SUCCESS" and prior["source_blob"]==warm.blob(seed) and prior["source_sha256"]==sha(seed),"prior source mismatch")
    require(len(prior["good_axioms"])==35 and len(p1["good_axioms"])==27 and all(prior["good_axioms"].get(k)==v for k,v in p1["good_axioms"].items()),"prior axiom lineage")
    prev=prior["receipt"]
    require_full_failure_observation(prev)
    err=complete_errors(prev,seed)
    require(len(err)==1 and err[0]["line"]==237 and "unsolved goals" in err[0]["message"] and "Equiv.swap" in err[0]["message"],"unmatched actual proof obstruction")
    line=choose_tactic_line(seed.decode(),err[0]["line"])
    require(line==240 and seed.decode().splitlines()[line-1]=="  simp only [Equiv.swap_apply_self]","bounded proof locator mismatch")
    old="  simp only [Equiv.swap_apply_self]\n"
    def room():
        require(len(records)<cfg["max_internal_rounds"] and time.monotonic()<client.codeai_deadline and client.calls<client.codeai_mcp_limit,"HOLD_REPAIR_BUDGET_EXHAUSTED")
    # The prior complete diagnostic is the authoritative starting observation.
    # Construct additional typed proof tactics from the actual residual Sigma equality.
    explicit=[
        "exact congrArg (fun g : Fin (m+1) → P n => (⟨⟨m,g⟩,i⟩ : MI n)) (funext (fun j => congrArg f (Equiv.swap_apply_self 0 i j)))",
        "have hf : (fun j : Fin (m+1) => f (Equiv.swap 0 i (Equiv.swap 0 i j))) = f := funext (fun j => congrArg f (Equiv.swap_apply_self 0 i j)); exact congrArg (fun g : Fin (m+1) → P n => (⟨⟨m,g⟩,i⟩ : MI n)) hf"
    ]
    probe=output/"native-probe"; probe.mkdir(exist_ok=False)
    seedpath=root/"codeai_candidates"/"AXUNativeR4"/"ObservedSeed"/"Candidate.lean"
    seedpath.parent.mkdir(parents=True,exist_ok=False); seedpath.write_bytes(seed)
    candidates=[]
    try:
        rel=str(seedpath.relative_to(root))
        goal=query(client,"lean_goal",{"file_path":rel,"line":line},probe/"goal.json")
        trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,"snippets":["assumption","simp","aesop"]+explicit},probe/"trials.json")
        warm.require_exact_source(seedpath,sha(seed))
        trial_items=trials.get("items",[])
        data={"source_sha256":sha(seed),"errors":err,"target_tactic_line":line,"lean_multi_attempt":trial_items,"full_source_examined":True}
        warm.write_json(probe/"typed-context.json",{"errors":err,"line":line,"goal":goal,"trials":trial_items,"source_sha256":sha(seed)})
        try:
            rule=mcp_tactic_provider(seed.decode(),[data])
            candidates.append((rule,"pinned_mcp_tactic_provider_zero_goal"))
        except Exception as exc:
            warm.write_json(probe/"standard-provider-obstruction.json",{"reason":type(exc).__name__+": "+str(exc)})
        for tactic in explicit:
            matches=[x for x in trial_items if isinstance(x,dict) and x.get("snippet")==tactic and x.get("timed_out") is False and x.get("goals")==[] and isinstance(x.get("diagnostics"),list) and not any(d.get("severity")=="error" for d in x["diagnostics"] if isinstance(d,dict))]
            if matches:
                candidates.append(({"expected_sha256":sha(seed),"old_text":old,"new_text":"  "+tactic+"\n","reason":"Actual MCP zero-goal typed Sigma congruence trial"},"typed_mcp_zero_goal"))
    except Exception as exc:
        warm.write_json(probe/"obstruction.json",{"reason":type(exc).__name__+": "+str(exc),"source_sha256":sha(seed)})
    # If a probe is inconclusive, the complete archived error supports hypotheses,
    # not certification. Each admitted alternative still needs full MCP+Lean.
    for tactic in explicit:
        rule={"expected_sha256":sha(seed),"old_text":old,"new_text":"  "+tactic+"\n","reason":"Bounded typed congruence candidate from exact archived residual Sigma equality"}
        candidates.append((rule,"diagnostic_bound_unverified_hypothesis"))
    try:
        last=None
        for rule,origin in candidates:
            room()
            raw=patch_source(seed.decode(),rule,max_changed_lines=8).encode()
            require(warm.source_contract(raw.decode())==warm.source_contract(seed.decode()),"target contract changed")
            key=sha(raw)
            if key in seen: continue
            seen.add(key)
            cid="AXUR4A"+str(len(records)+1)
            transitions.append({"candidate":cid,"origin":origin,"patch":rule,"prior_source_sha256":sha(seed),"new_sha256":key,"new_blob":warm.blob(raw),"selection_is_not_certification":True})
            warm.write_json(output/"internal-transitions.json",transitions)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AXU"/cid,cid)
            records.append(rec); last=(rec,path,raw)
            if rec["status"]==warm.GREEN:
                for k in ("full_source_evaluation","direct_full_source_evaluation"):
                    now={x["name"]:x["axioms"] for x in rec[k]["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
                    require(len(now)==42 and all(now.get(n)==a for n,a in prior["good_axioms"].items()),"R3 successful axiom sets not preserved")
                require(rec["gate_order"]==cfg["internal_gate_order"][:2],"gate order")
                warm.write_json(output/"prior-axiom-preservation.json",{"status":"SUCCESS","r3_matched":35,"r1_matched":27,"source_sha256":rec["sha256"]})
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AXU.lean").write_bytes(raw)
                warm.require_exact_source(green/"AXU.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                winners["AXU"]=rec["sha256"]
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"blob":rec["blob"],"sha256":rec["sha256"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                break
            require_full_failure_observation(rec)
        # Use the inherited native proof-repair operation on the last actual failure
        # only if there is remaining budget and the new exact source is distinct.
        while not winners and last is not None and len(records)<cfg["max_internal_rounds"]:
            room()
            rec,path,raw=last
            out=output/"internal-repair"/("R"+str(len(records)));out.mkdir(parents=True,exist_ok=False)
            patched,repair=native_proof_repair(client,rec,path,raw,out)
            require(warm.source_contract(patched.decode())==warm.source_contract(seed.decode()),"target contract changed")
            require(sha(patched) not in seen and sha(patched)!=sha(seed),"HOLD_REPEATED_FAILED_SOURCE")
            seen.add(sha(patched))
            cid="AXUR4A"+str(len(records)+1)
            transitions.append({"candidate":cid,"origin":"pinned_native_proof_repair","repair":repair})
            warm.write_json(output/"internal-transitions.json",transitions)
            rec,ob,path,log=observe_candidate(root,client,patched,group["declarations"],output/"AXU"/cid,cid)
            records.append(rec);last=(rec,path,patched)
            if rec["status"]==warm.GREEN:
                for k in ("full_source_evaluation","direct_full_source_evaluation"):
                    now={x["name"]:x["axioms"] for x in rec[k]["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
                    require(len(now)==42 and all(now.get(n)==a for n,a in prior["good_axioms"].items()),"R3 successful axiom sets not preserved")
                require(rec["gate_order"]==cfg["internal_gate_order"][:2],"gate order")
                warm.write_json(output/"prior-axiom-preservation.json",{"status":"SUCCESS","r3_matched":35,"r1_matched":27,"source_sha256":rec["sha256"]})
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AXU.lean").write_bytes(patched)
                warm.require_exact_source(green/"AXU.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                winners["AXU"]=rec["sha256"]
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"blob":rec["blob"],"sha256":rec["sha256"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
            else:
                require_full_failure_observation(rec)
        if not winners: reason="HOLD: bounded observed repair portfolio exhausted"
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)
        warm.write_json(output/"internal-obstruction.json",{"reason":reason,"transitions":transitions})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"internal_repair_transitions":transitions,"internal_loop_obstruction":reason,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_axu
raise SystemExit(warm.main())
