#!/usr/bin/env python3
"""Observation-bound AZB full-source repair search; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37AZB_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"AZBNativeR3"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AZB"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("AZB_REQUIRED_AXIOMS",{})
            require(coverage.get("complete") is True and coverage.get("terminal") is True and coverage.get("accounted_declarations")==len(decl) and not coverage.get("all_diagnostics"),"MCP strict complete diagnostic gate")
            observed_rows={r["name"]:r["axioms"] for r in coverage["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(len(observed_rows)==len(decl) and all(observed_rows.get(k)==v for k,v in required.items()),"MCP exact prior axiom gate")
            rec["mcp_gate"]="SUCCESS"
''',1)
old_limit='require(type(limit) is int and 1<=limit<=16,"same-source observation budget invalid")'
new_limit='require(type(limit) is int and 1<=limit<=48,"same-source observation budget invalid")'
assert src.count(old_limit)==1
src=src.replace(old_limit,new_limit,1)
compiled=compile(src,str(R14),"exec")
def azb_bounded_contract(t):
    """Exact declaration-local contract for this non-recursive AZB source.
    Do not let a proof-form change consume subsequent declaration headers.
    Definitions and top-level scaffolding are retained byte-for-byte.
    """
    import re
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37AZB_\w+)\b",t))
    assert len(starts)==11 and len({m.group(2) for m in starts})==11
    all_starts=list(re.finditer(r"(?m)^(?:def|theorem)\s+\w+",t))
    assert [m.start() for m in starts]==[m.start() for m in all_starts]
    rows=[]
    for i,m in enumerate(starts):
        block=t[m.start():starts[i+1].start() if i+1<len(starts) else len(t)]
        parts=re.split(r"\s*:=",block,maxsplit=1)
        assert len(parts)==2
        header,body=parts
        if m.group(1)=="def":
            rows.append((m.group(2),header,block))
        else:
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
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="bb7ceb822085dbd8b53e649443e95eb6e0450f89"
    assert len(candidate.splitlines())==232 and len(group["declarations"])==11
    t=candidate.decode()
    contract=azb_bounded_contract(t)
    f=pack["codeai_repair"]["failed_r2"]
    p=f["patch"]
    assert t.count(p["after"])==1
    prior=t.replace(p["after"],p["before"],1)
    assert hashlib.sha256(prior.encode()).hexdigest()==f["candidates"][1]["sha256"]
    assert azb_bounded_contract(prior)==contract
    p=f["internal_patch"]
    assert prior.count(p["after"])==1
    a0=prior.replace(p["after"],p["before"],1)
    assert hashlib.sha256(a0.encode()).hexdigest()==f["candidates"][0]["sha256"]
    assert azb_bounded_contract(a0)==contract
    failed=pack["codeai_repair"]["failed_r1"]
    historical=a0
    for patch in reversed(failed["patches"]):
        assert historical.count(patch["after"])==1
        historical=historical.replace(patch["after"],patch["before"],1)
    assert hashlib.sha256(historical.encode()).hexdigest()==failed["source_sha256"]
    scope=failed["patches"][0]
    assert azb_bounded_contract(historical.replace(scope["before"],scope["after"],1))==contract
    assert azb_bounded_contract(t.replace(scope["after"],scope["before"],1))!=contract
    replay=historical
    for patch in failed["patches"]:
        assert replay.count(patch["before"])==1
        replay=replay.replace(patch["before"],patch["after"],1)
    assert replay==a0
    assert a0.replace(f["internal_patch"]["before"],f["internal_patch"]["after"],1)==prior
    assert prior.replace(f["patch"]["before"],f["patch"]["after"],1)==t
    for old,new in (("StrictMono phi","Monotone phi"),
                    ("⟨Ces beta S (gamma : Measure P) n,","⟨(gamma : Measure P),"),
                    ("import Mathlib.Tactic","import Mathlib"),
                    ("#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_stationary_coupling","#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_cesaro_defect")):
        assert old in t and azb_bounded_contract(t.replace(old,new,1))!=contract
    print("AZB_R3_HOST_REGRESSION_SUCCESS: fixed input, bounded contract and four negative mutation tests",flush=True)
    raise SystemExit(0)
exec(compiled,globals())

def azb_targets(t):
    # Handle equation-style recursive definitions as well as := declarations.
    starts=list(re.finditer(r"(?m)^(?:def|theorem) p4Q2PZ37AZB_\w+",t))
    return [re.split(r"\s*:=|\n  \|",t[m.start():starts[i+1].start() if i+1<len(starts) else len(t)],maxsplit=1)[0] for i,m in enumerate(starts)]

def evaluate_azb(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    group,entries=groups["AZB"]
    require(len(entries)==1 and entries[0][0]["id"]=="AZBR3Seed","exact seed")
    _,seed=entries[0]
    decl=group["declarations"]
    require(len(decl)==11,"declaration inventory")
    receipt=json.loads(os.environ["AZA_CACHE_RECEIPT"])
    expect=cfg["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"aza-parent-replay.json").read_text())
    require(parent["sandbox_digest"]==cfg["parent_sandbox"]["digest"] and parent["source_blob"]==cfg["parent_sandbox"]["source_blob"] and parent["source_sha256"]==cfg["parent_sandbox"]["source_sha256"] and parent["independent_digest"]==expect["independent_digest"] and parent["axiom_count"]==24 and parent["verified_files"]==8 and parent["full_index_verified"]==26 and parent["compact_files_verified"]==21,"AZA parent evidence mismatch")
    prior1_raw=(output/"azb-r1-repair-replay.json").read_bytes()
    prior1=json.loads(prior1_raw)
    prior=json.loads((output/"azb-r2-repair-replay.json").read_text())
    f=cfg["failed_r2"]
    require(sha(prior1_raw)==f["prior_r1_receipt_sha256"] and prior1["terminal"] and prior1["target_contract_preserved"] and len(prior1["protected_axioms"])==2,"actual R1 replay matches R2 archive")
    require(prior["head"]==f["head"] and prior["terminal"] is True and prior["observations"]==2 and prior["full_index_verified"]==28 and prior["compact_files_verified"]==23 and prior["revised_sha256"]==sha(seed)==f["revised_sha256"] and prior["revised_blob"]==warm.blob(seed) and prior["target_contract_preserved"] is True,"actual R2 terminal replay")
    import zipfile
    with zipfile.ZipFile(output/"AZB-R2-compact.zip") as previous:
        a0=previous.read("AZB/AZBR2A0/Candidate.lean")
        a1=previous.read("AZB/AZBR2A1/Candidate.lean")
    require(sha(a0)==f["candidates"][0]["sha256"] and sha(a1)==f["candidates"][1]["sha256"] and azb_bounded_contract(a0.decode())==azb_bounded_contract(a1.decode())==azb_bounded_contract(seed.decode()) and azb_targets(a1.decode())==azb_targets(seed.decode()),"historical declaration-local contract")
    protected=dict(prior["protected_axioms"])
    require(len(protected)==7 and set(protected)<=set(decl) and all(set(a)=={"Classical.choice","Quot.sound","propext"} for a in protected.values()) and all(protected.get(k)==v for k,v in prior1["protected_axioms"].items()),"R1 and R2 protected axiom inventory")
    queue=[(seed,{"origin":"AZB R3 exact ENNReal inverse and natCast toReal transport from observed R2A1 terminal goal","parent_head":pack["baseline_commit"],"parent_replay":parent,"r1_repair_replay":prior1,"r2_repair_replay":prior})]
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
        require(azb_bounded_contract(patched.decode())==azb_bounded_contract(seed.decode()),"theorem target/import/audit contract changed")
        require(len(azb_targets(seed.decode()))==len(decl) and azb_targets(patched.decode())==azb_targets(seed.decode()),"all declaration statements must be retained")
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
            seen.add(key);cid="AZBR3A"+str(len(records))
            transitions.append({**transition,"candidate":cid,"source_sha256":key})
            persist()
            globals()["AZB_REQUIRED_AXIOMS"]=dict(protected)
            rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"AZB"/cid,cid)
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
                (green/"AZB.lean").write_bytes(raw)
                warm.require_exact_source(green/"AZB.lean",key)
                rec["gate_order"].append("output")
                warm.write_json(green/"receipt.json",rec)
                winners["AZB"]=key
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":key,"blob":warm.blob(raw),"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                break
            plan(rec,raw,path,cid)
        if not winners: reason="HOLD: bounded admissible repair routes exhausted" if not queue else "HOLD: evaluation budget exhausted"
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        hold(seed,"search",reason)
    if reason: warm.write_json(output/"internal-obstruction.json",{"reason":reason,"remaining_candidates":len(queue),"obstructions":obstructions})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"internal_repair_transitions":transitions,"internal_loop_obstruction":reason,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_azb
raise SystemExit(warm.main())
