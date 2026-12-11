#!/usr/bin/env python3
"""Observation-bound AZY full-source repair search; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37AZY_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"AZYNativeR3"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AZY"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("AZY_REQUIRED_AXIOMS",{})
            require(coverage.get("complete") is True and coverage.get("terminal") is True and coverage.get("accounted_declarations")==len(decl) and not coverage.get("all_diagnostics"),"MCP strict complete diagnostic gate")
            observed_rows={r["name"]:r["axioms"] for r in coverage["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(len(observed_rows)==len(decl) and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in observed_rows.values()) and all(observed_rows.get(k)==v for k,v in required.items()),"MCP exact standard and prior axiom gate")
            rec["mcp_gate"]="SUCCESS"
''',1)
old_limit='require(type(limit) is int and 1<=limit<=16,"same-source observation budget invalid")'
new_limit='require(type(limit) is int and 1<=limit<=48,"same-source observation budget invalid")'
assert src.count(old_limit)==1
src=src.replace(old_limit,new_limit,1)
compiled=compile(src,str(R14),"exec")
def azy_bounded_contract(t):
    """Exact declaration-local contract for AZY genuine Wilson conditional entropy dissipation.
    Do not let a proof-form change consume subsequent declaration headers.
    Definitions and top-level scaffolding are retained byte-for-byte.
    """
    import re
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37AZY_\w+)\b",t))
    assert len(starts)==17 and len({m.group(2) for m in starts})==17
    all_starts=list(re.finditer(r"(?m)^(?:def|theorem)\s+\w+",t))
    assert [m.start() for m in starts]==[m.start() for m in all_starts]
    rows=[]
    for i,m in enumerate(starts):
        block=t[m.start():starts[i+1].start() if i+1<len(starts) else len(t)]
        if m.group(1)=="def":
            rows.append((m.group(2),block))
        else:
            parts=re.split(r"\s*:=",block,maxsplit=1)
            assert len(parts)==2
            header,body=parts
            rows.append((m.group(2),header,tuple(l for l in body.splitlines()[1:] if l and not l[0].isspace())))
    return (t[:starts[0].start()],tuple(rows),tuple(re.findall(r"(?m)^import .+$",t)),
            tuple(re.findall(r"(?m)^#print axioms (\S+)\s*$",t)))

if "--host-regression" in sys.argv:
    pack=json.loads(Path(os.environ["PACK"]).read_text())
    limit=pack["codeai_repair"]["max_same_source_observations"]
    assert new_limit in src and old_limit not in src
    assert type(limit) is int and limit==48
    group=pack["groups"][0]
    entry=group["candidates"][0]
    candidate=(ROOT/entry["path"]).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="0cd3605b63e0b7033fdbe69c6f8533089cb5bf93"
    assert len(candidate.splitlines())==249 and len(group["declarations"])==17
    t=candidate.decode()
    contract=azy_bounded_contract(t)
    prior=(ROOT/entry["path"]).with_name("r1-observed.lean.txt").read_bytes()
    pin=pack["codeai_repair"]["azy_r1_failure"]
    assert hashlib.sha1(b"blob "+str(len(prior)).encode()+b"\0"+prior).hexdigest()==pin["source_blob"]
    assert hashlib.sha256(prior).hexdigest()==pin["source_sha256"]
    assert contract==azy_bounded_contract(prior.decode())
    prior2=(ROOT/entry["path"]).with_name("r2-observed.lean.txt").read_bytes()
    pin2=pack["codeai_repair"]["azy_r2_failure"]
    assert hashlib.sha1(b"blob "+str(len(prior2)).encode()+b"\0"+prior2).hexdigest()==pin2["source_blob"]
    assert hashlib.sha256(prior2).hexdigest()==pin2["source_sha256"]
    assert contract==azy_bounded_contract(prior2.decode())
    for old,new in [("0 < a","0 ≤ a"),("hDS : D ⊆ S","hDS : D = S"),("x * Real.log x","x"),("m * (Real.log x - Real.log m) ≤ x - m","m * (Real.log x - Real.log m) ≤ x + m"),("R beta D (fun V => Phi (f V)) U - Phi (R beta D f U)","0"),("import Mathlib.Tactic","import Mathlib"),("#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_phi","#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_log_tangent")]:
        assert old in t and azy_bounded_contract(t.replace(old,new,1))!=contract
    print("AZY_R3_HOST_REGRESSION_SUCCESS: fixed source, exact definitions and theorem contract, seven negative mutation tests",flush=True)
    raise SystemExit(0)
exec(compiled,globals())

def azy_targets(t):
    # Handle equation-style recursive definitions as well as := declarations.
    starts=list(re.finditer(r"(?m)^(?:def|theorem) p4Q2PZ37AZY_\w+",t))
    return [re.split(r"\s*:=|\n  \|",t[m.start():starts[i+1].start() if i+1<len(starts) else len(t)],maxsplit=1)[0] for i,m in enumerate(starts)]

def evaluate_azy(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    group,entries=groups["AZY"]
    require(len(entries)==1 and entries[0][0]["id"]=="AZYR3Seed","exact seed")
    _,seed=entries[0]
    decl=group["declarations"]
    require(len(decl)==17,"declaration inventory")
    receipt=json.loads(os.environ["AZX_CACHE_RECEIPT"])
    expect=cfg["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"azx-parent-replay.json").read_text())
    pin=cfg["parent_sandbox"]
    require(parent["canonical"]==pack["baseline_commit"] and parent["sandbox_digest"]==pin["digest"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"] and parent["independent_digest"]==expect["independent_digest"] and parent["axiom_count"]==22 and parent["verified_files"]==8 and parent["full_index_verified"]==37 and parent["compact_files_verified"]==37,"AZX parent evidence mismatch")
    require(parent["historical_actual_archives_rechecked"] and parent["historical_pack_sha256"]==pin["historical_pack_sha256"] and parent["historical_audit_blob"]==pin["historical_audit_blob"] and parent["historical_receipts"]==pin["historical_receipts"],"exact historical audit replay")
    require(all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact historical receipts")
    require(all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in parent["parent_axioms"].values()),"parent axiom sets")
    require(parent["historical_failure_audit_blob"]==pin["historical_failure_audit_blob"],"exact historical failure audit")
    replay=json.loads((output/"azy-r1-failure-replay.json").read_text())
    failure=cfg["azy_r1_failure"]
    require(replay["source_sha256"]==failure["source_sha256"] and replay["protected_axioms"]==failure["protected_axioms"] and replay["full_index_verified"]==35 and replay["diagnostic_lines"]==[109,164,167] and replay["classification"]==failure["classification"],"exact AZY R1 failed observation replay")
    replay2=json.loads((output/"azy-r2-failure-replay.json").read_text())
    failure2=cfg["azy_r2_failure"]
    require(replay2["source_sha256"]==failure2["source_sha256"] and replay2["protected_axioms"]==failure2["protected_axioms"] and replay2["full_index_verified"]==36 and replay2["diagnostic_lines"]==[174] and replay2["classification"]==failure2["classification"],"exact AZY R2 failed observation replay")
    require(all(replay2["protected_axioms"].get(k)==v for k,v in replay["protected_axioms"].items()),"R2 must retain every R1 protected set")
    protected=dict(replay2["protected_axioms"])
    queue=[(seed,{"origin":"AZY actual Wilson conditional entropy balance and logarithmic generator dissipation","parent_head":pack["baseline_commit"],"parent_replay":parent})]
    records=[];transitions=[];obstructions=[];winners={};seen=set();queued={sha(seed)}
    reason=None
    standard={"Classical.choice","Quot.sound","propext"}
    def persist():
        warm.write_json(output/"internal-candidate-records.json",records)
        warm.write_json(output/"internal-transitions.json",transitions)
        warm.write_json(output/"internal-obstructions.json",obstructions)
    def room():
        return len(records)<cfg["max_candidate_evaluations"] and time.monotonic()<client.codeai_deadline and client.calls<client.codeai_mcp_limit
    def hold(raw,stage,detail):
        obstructions.append({"source_sha256":sha(raw),"stage":stage,"reason":str(detail)[:2000]})
        persist()
    def admit(raw,old,new,why,origin):
        require(old!=new and raw.decode().count(old)==1,"exact unique repair span required")
        patched=raw.decode().replace(old,new,1).encode()
        require(azy_bounded_contract(patched.decode())==azy_bounded_contract(seed.decode()),"theorem target/import/audit contract changed")
        require(len(azy_targets(seed.decode()))==len(decl) and azy_targets(patched.decode())==azy_targets(seed.decode()),"all declaration statements must be retained")
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",patched.decode()),"forbidden construct")
        key=sha(patched)
        if key in seen or key in queued: return
        queue.append((patched,{"origin":origin,"prior_sha256":sha(raw),"new_sha256":key,"new_blob":warm.blob(patched),"old_text":old,"new_text":new,"reason":why}))
        queued.add(key)
    def plan(rec,raw,path,cid):
        require_full_failure_observation(rec)
        cov=rec["full_source_evaluation"]
        require(cov["terminal"] and cov["complete"] and cov["source_sha256"]==sha(raw) and cov["accounted_declarations"]==len(decl) and cov["observed_scope"]==[1,len(raw.splitlines())],"full source required")
        out=output/"internal-repair"/cid
        out.mkdir(parents=True,exist_ok=False)
        classes={}
        for row in cov["rows"]:
            own=row["diagnostics"]; status=row["status"]
            cls=("direct" if any(d["severity"]=="error" for d in own) else
                 "warning" if any(d["severity"]=="warning" for d in own) else
                 "clean" if status=="AXIOM_OBSERVED_STANDARD_ONLY" else
                 "dependency_obstruction" if status=="AXIOM_OBSTRUCTION" else "unobserved")
            classes[row["name"]]=cls
        require(len(classes)==len(decl),"incomplete classification")
        warm.write_json(out/"whole-source-repair-plan.json",{"source_sha256":sha(raw),"scope":cov["observed_scope"],"rows":cov["rows"],"classifications":classes,"all_diagnostics":cov["all_diagnostics"],"protected_axioms":protected,"repair_order":"all rows classified before any generation","source_contract_preserved":True})
        require("unobserved" not in classes.values(),"unobserved declaration cannot authorize repair")
        if rec.get("failure_stage")=="direct_lean":
            hold(raw,"direct_after_mcp","MCP and direct Lean discrepancy; no proof edit from direct output alone")
            return
        errors=list(cov["all_diagnostics"])
        require(errors,"HOLD no concrete diagnostic")
        lines=raw.decode().splitlines(keepends=True)
        positions=sorted({d["line"] for d in errors if type(d.get("line")) is int and 1<=d["line"]<=len(lines)})
        for line in positions:
            if not room(): break
            old=lines[line-1]; stripped=old.strip()
            own=[d for d in errors if d.get("line")==line]
            if raw.decode().count(old)!=1:
                hold(raw,"nonunique_span",line)
                continue
            try:
                # Only a complete tactic span with actual matching diagnostics may be edited.
                if (len(own)==1 and own[0]["severity"]=="warning" and stripped.startswith("change ")
                    and "tactic does nothing" in own[0]["message"]
                    and "linter.unusedTactic" in own[0]["message"]
                    and all(stripped.count(l)==stripped.count(r) for l,r in [("(",")"),("[","]"),("{","}")])
                    and line<len(lines) and len(lines[line])-len(lines[line].lstrip())==len(old)-len(old.lstrip())):
                    admit(raw,old,"","Remove only the observed complete no-op change tactic; whole-source reevaluation required","diagnostic_unused_change_removal")
                    continue
                if any("no goals to be solved" in d["message"].lower() for d in own) and stripped in ("rfl","ring","simp","assumption"):
                    admit(raw,old,"\n","Remove the standalone tactic after actual goal closure","diagnostic_structural_removal")
                    continue
                if all(d["severity"]=="warning" for d in own) and any("never executed" in d["message"] for d in own):
                    m=re.fullmatch(r"( +field_simp(?: \[[^\]\n]+\])?) <;> ring\n",old)
                    if m:
                        admit(raw,old,m.group(1)+"\n","Remove only the unreachable ring suffix","diagnostic_structural_removal")
                        continue
                if not re.match(r"^(?:simp|simpa|rw|exact|apply|rfl|aesop|ring|linarith|omega|positivity|assumption|fun_prop)\b",stripped) or stripped.endswith((",",":= by","=>")) or any(stripped.count(a)!=stripped.count(b) for a,b in [("(",")"),("[","]"),("{","}")]) or (line<len(lines) and len(lines[line])-len(lines[line].lstrip())>len(old)-len(old.lstrip()) and lines[line].strip()):
                    hold(raw,"requires_typed_or_multiline_structural_repair",{"line":line,"diagnostics":own})
                    continue
                for d in own:
                    if "This simp argument is unused:" in d["message"]:
                        name=d["message"].split("This simp argument is unused:",1)[1].strip().splitlines()[0].strip()
                        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*",name):
                            new=old.replace(", "+name+"]","]").replace(name+", ","").replace(", "+name+",",",")
                            if new!=old:
                                admit(raw,old,new,"Remove only the specifically diagnosed unused simp argument","diagnostic_structural_removal")
                if not any(d["severity"]=="error" for d in own): continue
                local=out/("line-"+str(line));local.mkdir(exist_ok=False)
                rel=str(path.relative_to(root))
                goal=query(client,"lean_goal",{"file_path":rel,"line":line},local/"goal.json")
                if re.search(r"\bsorry(?:Ax)?\b",json.dumps(goal,ensure_ascii=False)):
                    hold(raw,"ill_typed_goal_not_repair_authority",{"line":line})
                    continue
                snippets=["assumption","rfl","simp","aesop","omega","exact?","positivity","fun_prop"]
                trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,"snippets":snippets},local/"trials.json")
                warm.require_exact_source(path,sha(raw))
                for item in trials.get("items",[]):
                    if isinstance(item,dict) and item.get("timed_out") is False and item.get("goals")==[] and isinstance(item.get("diagnostics"),list) and not any(d.get("severity") in ("error","warning") for d in item["diagnostics"] if isinstance(d,dict)) and item.get("snippet") in snippets:
                        indent=re.match(r"^ +",old)
                        if indent and old.endswith("\n"):
                            admit(raw,old,indent.group(0)+item["snippet"]+"\n","Complete tactic with actual zero-goal MCP trial; full source reevaluation required","observed_mcp_trial")
            except Exception as exc:
                hold(raw,"repair_obstruction",str(exc))
    try:
        while queue and room():
            raw,transition=queue.pop(0);key=sha(raw);queued.discard(key)
            if key in seen: continue
            seen.add(key);cid="AZYR3A"+str(len(records))
            transitions.append({**transition,"candidate":cid,"source_sha256":key})
            persist()
            globals()["AZY_REQUIRED_AXIOMS"]=dict(protected)
            rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"AZY"/cid,cid)
            records.append(rec);persist()
            cov=rec.get("full_source_evaluation")
            require(isinstance(cov,dict) and cov.get("complete") is True and cov.get("terminal") is True and cov.get("source_sha256")==key,"HOLD incomplete full-source observation; no edit")
            good={x["name"]:x["axioms"] for x in cov["rows"] if x["status"] in ("AXIOM_OBSERVED_STANDARD_ONLY","DIAGNOSTIC_PRESENT") and x["axioms"] is not None and set(x["axioms"])<=standard and not any(d["severity"]=="error" for d in x["diagnostics"])}
            if not all(good.get(n)==a for n,a in protected.items()):
                hold(raw,"prior_axiom_regression","rejected candidate; no promotion")
                continue
            protected.update(good)
            warm.write_json(output/"observed-axiom-preservation.json",{"candidate":cid,"source_sha256":key,"axioms":protected})
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==cfg["internal_gate_order"][:2] and rec["mcp_gate"]=="SUCCESS" and rec["direct_gate"]=="SUCCESS","ordered strict gate")
                for gate in ("full_source_evaluation","direct_full_source_evaluation"):
                    ax={x["name"]:x["axioms"] for x in rec[gate]["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
                    require(len(ax)==len(decl) and ax==protected and not rec[gate]["all_diagnostics"],"full exact axiom preservation")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AZY.lean").write_bytes(raw)
                warm.require_exact_source(green/"AZY.lean",key)
                rec["gate_order"].append("output")
                warm.write_json(green/"receipt.json",rec)
                winners["AZY"]=key
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":key,"blob":warm.blob(raw),"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                break
            plan(rec,raw,path,cid)
        if not winners: reason="HOLD: bounded admissible repair routes exhausted" if not queue else "HOLD: evaluation budget exhausted"
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        hold(seed,"search",reason)
    if reason: warm.write_json(output/"internal-obstruction.json",{"reason":reason,"remaining_candidates":len(queue),"obstructions":obstructions})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"internal_repair_transitions":transitions,"internal_loop_obstruction":reason,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_azy
raise SystemExit(warm.main())
