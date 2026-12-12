#!/usr/bin/env python3
"""Observation-bound BAH full-source repair search; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAH_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BAHNativeR2"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAH"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAH_REQUIRED_AXIOMS",{})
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
def bah_bounded_contract(t):
    """Exact declaration-local contract for BAH genuine Wilson integrated entropy dissipation.
    Do not let a proof-form change consume subsequent declaration headers.
    Definitions and top-level scaffolding are retained byte-for-byte.
    """
    import re
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37BAH_\w+)\b",t))
    assert len(starts)==13 and len({m.group(2) for m in starts})==13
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
    assert new_limit in src and old_limit not in src and type(limit) is int and limit==48
    group=pack["groups"][0]
    entry=group["candidates"][0]
    candidate=(ROOT/entry["path"]).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="199ab3f88316d3ffb6881c6f1c4e8ddfb4b81cc6"
    assert len(candidate.splitlines())==232 and len(group["declarations"])==13
    t=candidate.decode()
    contract=bah_bounded_contract(t)
    assert len(contract[1])==13
    prior=(ROOT/entry["path"]).with_name("r1-observed.lean.txt").read_bytes()
    pin=pack["codeai_repair"]["bah_r1_failure"]
    assert hashlib.sha256(prior).hexdigest()==pin["source_sha256"] and len(prior.splitlines())==220
    assert bah_bounded_contract(prior.decode())==contract
    expected=prior.decode()
    assert len(pin["repair_spans"])==2
    for before,after in pin["repair_spans"]:
        assert expected.count(before)==1
        expected=expected.replace(before,after,1)
    assert expected==t and hashlib.sha256(candidate).hexdigest()==pin["candidate_sha256"]
    assert len(pin["protected_axioms"])==8 and set(pin["protected_axioms"])<=set(group["declarations"])
    for old,new in [("(ha : 0 < a)","(ha : 1 < a)"),("(hx : 0 < x)","(hx : 1 < x)"),("(hU : Ext S A U)","(hU : Ext S A V)"),("import Mathlib.Tactic","import Mathlib"),("#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_contrast_nonneg\n","#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_contrast_cont\n")]:
        assert old in t and bah_bounded_contract(t.replace(old,new,1))!=contract
    print("BAH_R2_HOST_REGRESSION_SUCCESS: exact theorem contract, five negative mutation tests",flush=True)
    raise SystemExit(0)
exec(compiled,globals())

def bah_targets(t):
    # Handle equation-style recursive definitions as well as := declarations.
    starts=list(re.finditer(r"(?m)^(?:def|theorem) p4Q2PZ37BAH_\w+",t))
    return [re.split(r"\s*:=|\n  \|",t[m.start():starts[i+1].start() if i+1<len(starts) else len(t)],maxsplit=1)[0] for i,m in enumerate(starts)]

def evaluate_bah(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    group,entries=groups["BAH"]
    require(len(entries)==1 and entries[0][0]["id"]=="BAHR2Seed","exact seed")
    _,seed=entries[0]
    decl=group["declarations"]
    require(len(decl)==13,"declaration inventory")
    receipt=json.loads(os.environ["BAG_CACHE_RECEIPT"])
    expect=cfg["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"bag-parent-replay.json").read_text())
    pin=cfg["parent_sandbox"]
    require(parent["canonical"]==pack["baseline_commit"] and parent["sandbox_digest"]==pin["digest"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"] and parent["independent_digest"]==expect["independent_digest"] and parent["axiom_count"]==6 and parent["verified_files"]==8 and parent["full_index_verified"]==54 and parent["compact_files_verified"]==54,"BAG parent evidence mismatch")
    require(parent["historical_actual_archives_rechecked"] and parent["historical_pack_sha256"]==pin["historical_pack_sha256"] and parent["historical_audit_blob"]==pin["historical_audit_blob"] and parent["historical_receipts"]==pin["historical_receipts"],"exact historical audit replay")
    require(all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact historical receipts")
    require(all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in parent["parent_axioms"].values()),"parent axiom sets")
    infra=json.loads((output/"bag-r1-infrastructure-replay.json").read_text())
    old=cfg["bag_r1_infrastructure_failure"]
    require(infra["actual_archives_rechecked"] and infra["exact_one_line_audit_repair"] and not infra["proof_observed"] and infra["head"]==old["head"] and infra["unchanged_pack_blob"]==old["pack_blob"],"BAG infrastructure replay")
    prior=cfg["bah_r1_failure"]
    previous=json.loads((output/"bah-r1-failure-replay.json").read_text())
    require(previous["r1_actual_archives_rechecked"] and previous["whole_source_observed"] and not previous["prior_candidate_accepted"],"R1 actual failure replay")
    require(previous["source_sha256"]==prior["source_sha256"] and previous["protected_axioms"]==prior["protected_axioms"] and previous["parent_replay_sha256"]==prior["hashes"]["bag-parent-replay.json"],"R1 exact protected axiom binding")
    protected=dict(prior["protected_axioms"])
    require(len(protected)==8 and set(protected)<=set(decl) and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values()),"eight protected R1 axiom sets")
    require(previous["r2_source_sha256"]==sha(seed) and cfg["max_candidate_evaluations"]==1,"fixed R2 proof-only repair budget")
    queue=[(seed,{"origin":"BAH genuine Wilson conditional fibre entropy comparison","parent_head":pack["baseline_commit"],"parent_replay":parent})]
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
        require(bah_bounded_contract(patched.decode())==bah_bounded_contract(seed.decode()),"theorem target/import/audit contract changed")
        require(len(bah_targets(seed.decode()))==len(decl) and bah_targets(patched.decode())==bah_targets(seed.decode()),"all declaration statements must be retained")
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
            seen.add(key);cid="BAHR2A"+str(len(records))
            transitions.append({**transition,"candidate":cid,"source_sha256":key})
            persist()
            globals()["BAH_REQUIRED_AXIOMS"]=dict(protected)
            rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAH"/cid,cid)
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
                (green/"BAH.lean").write_bytes(raw)
                warm.require_exact_source(green/"BAH.lean",key)
                rec["gate_order"].append("output")
                warm.write_json(green/"receipt.json",rec)
                winners["BAH"]=key
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":key,"blob":warm.blob(raw),"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                break
            plan(rec,raw,path,cid)
        if not winners: reason="HOLD: bounded admissible repair routes exhausted" if not queue else "HOLD: evaluation budget exhausted"
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        hold(seed,"search",reason)
    if reason: warm.write_json(output/"internal-obstruction.json",{"reason":reason,"remaining_candidates":len(queue),"obstructions":obstructions})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"internal_repair_transitions":transitions,"internal_loop_obstruction":reason,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_bah
raise SystemExit(warm.main())
