#!/usr/bin/env python3
"""R17: reuse the successful kernel search and repair only emitted coercions."""
import hashlib
import json
import os
import zipfile
from pathlib import Path
P15=Path("diagnostics/pz37avl/codeai-r15-complete-feedback-v1/run_codeai.py")
P17=Path("diagnostics/pz37avl/codeai-r17-exact-coercion-repair-v1")
HISTORY=json.loads((P17/"R16B-artifact-binding.json").read_text())
prev=P15.read_bytes()
assert hashlib.sha1(b"blob "+str(len(prev)).encode()+b"\0"+prev).hexdigest()=="558febb2a6781ce148f554cd8ac27f16efea7b78"
tail='\nif "--r15-host-regression" in sys.argv:\n    host_regression()\nelse:\n    warm.evaluate=evaluate\n    raise SystemExit(warm.main())\n'
assert prev.decode().endswith(tail)
exec(compile(prev.decode()[:-len(tail)],str(P15),"exec"),globals())
r15_edit=diagnostic_helper_edit
r15_batch=native_proof_repair

def checkpoint(root,pack,group,out=None):
    ev=HISTORY
    archive=Path(os.environ["R16B_ARTIFACT"])
    require(sha(archive.read_bytes())==ev["artifact_sha256"],"R16B artifact bytes differ")
    with zipfile.ZipFile(archive) as z:
        members={}
        for name,digest in ev["member_sha256"].items():
            require(z.namelist().count(name)==1,"ambiguous evidence member")
            members[name]=z.read(name)
            require(sha(members[name])==digest,"artifact member differs: "+name)
    def j(name): return json.loads(members[name])
    search=j("kernel-search-0/observation/receipt.json")
    rec=j("AVL/R14A0/receipt.json")
    gen=j("kernel-search-0/generation.json")
    routes=j("kernel-search-0/routes.json")
    summary=j("summary.json")
    synthesis=j("native/R14A0/codeai-synthesis.json")
    old=members["AVL/R14A0/Candidate.lean"]
    require(pack["baseline_commit"]==ev["baseline"] and summary["baseline_commit"]==ev["baseline"] and summary["baseline_tree_preserved"] is True,"baseline mismatch")
    require(search["source_head"]==rec["source_head"]==ev["source_head"],"historical head mismatch")
    require(search["sha256"]==sha(members["kernel-search-0/observation/Candidate.lean"])==gen["search_source_sha256"] and search["direct_log_sha256"]==sha(members["kernel-search-0/observation/direct.log"])==gen["search_log_sha256"],"successful search input mismatch")
    require(search["status"]==warm.GREEN and search["gate_order"]==["real_lean_mcp","direct_lean"] and search["mcp_gate"]==search["direct_gate"]=="SUCCESS" and search["direct_audit"]==search["mcp_audit"] and search["direct_audit"]["audited_declarations"]==group["declarations"] and not search["direct_audit"]["sorryAx"] and search["direct_audit"]["error_count"]==search["direct_audit"]["warning_count"]==0 and search["full_source_evaluation"]["complete"] and search["direct_full_source_evaluation"]["complete"],"R16B search certification differs")
    require(gen["status"]=="KERNEL_GENERATED_ALL_SLOTS" and gen["generated_slots"]==len(routes)==5 and {r["slot"] for r in routes}==set(pack["codeai_repair"]["slots"]),"generated route inventory differs")
    require(gen["candidate_sha256"]==sha(old)==ev["source_sha256"]==rec["sha256"] and gen["candidate_blob"]==warm.blob(old)==ev["source_blob"]==rec["blob"],"generated source mismatch")
    require(old==members["native/R14A0/codeai-emitted-R14A0.lean"]==members["kernel-search-0/Generated.lean"] and synthesis["result"]["status"]=="ready","CodeAI emitted source mismatch")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"]
    require(cov["terminal"] is True and cov["partial"] is False and cov["accounted_declarations"]==43 and cov["last_audit_line"]==459 and [r["name"] for r in cov["rows"]]==group["declarations"] and rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"],"R16B terminal failure mismatch")
    require([d["line"] for d in complete_errors(rec,old)]==[373,381],"R16B error inventory differs")
    require([x["name"].split("p4Q2PZ37AVL_")[-1] for x in j("internal-repair/R2/all-proof-repair-observations.json")]==["left_fixed","right_fixed"],"prior all-goal observations differ")
    require(warm.source_contract(old.decode())==warm.source_contract((root/pack["codeai_repair"]["candidate_path"]).read_text()),"target contract differs")
    if out is not None:
        out.mkdir(parents=True,exist_ok=False)
        for name in ("AVL/R14A0/Candidate.lean","AVL/R14A0/receipt.json","kernel-search-0/observation/receipt.json","kernel-search-0/generation.json","kernel-search-0/routes.json","internal-repair/R2/all-proof-repair-observations.json"):
            p=out/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(members[name])
        warm.write_json(out/"artifact-binding.json",ev)
    return old,rec,gen,search

OLD="Submodule.map (↑(p4Q2PZ37AVC_flat (a + b + c + d) q))"
NEW="Submodule.map (p4Q2PZ37AVC_flat (a + b + c + d) q).toLinearMap"

def diagnostic_helper_edit(failure):
    if failure.stage=="emitted_coercion":
        require_full_failure_observation(failure.record)
        errors=complete_errors(failure.record,failure.raw)
        text=failure.helper.decode()
        require(failure.helper==failure.raw and len(errors)==2 and text.count(OLD)==2 and NEW not in text,"coercion occurrence mismatch")
        rows=failure.record["full_source_evaluation"]["rows"]
        lines=text.splitlines()
        slots=[]
        for d in errors:
            hits=[r for r in rows if r["declaration_line"]<=d["line"]<=r["end_line"]]
            require(len(hits)==1 and "Application type mismatch" in d["message"] and "Submodule.map ?m." in d["message"] and "p4Q2PZ37AVL_supported_fixed" in d["message"] and "p4Q2PZ37AVC_flat" in d["message"],"diagnostic not an observed coercion mismatch")
            row=hits[0]
            require("\n".join(lines[row["declaration_line"]-1:row["end_line"]]).count(OLD)==1,"exact affected declaration differs")
            slots.append(row["name"].split("p4Q2PZ37AVL_")[-1])
        require(slots==["left_fixed","right_fixed"],"affected declaration set differs")
        # Existing range and fixedness declarations contain this explicit
        # linear-map projection already. Only the lost printed coercion changes.
        require(text.count(".toLinearMap")>=2,"explicit linear-map projection not observed")
        new=text.replace(OLD,NEW)
        require(new.replace(NEW,OLD)==text and warm.source_contract(new)==warm.source_contract(text) and sha(new)==HISTORY["expected_repair_sha256"],"coercion repair changed nonlocal bytes")
        return {"old_text":text,"new_text":new,"rule":"observed_submodule_map_coercion_explicit_toLinearMap","error":errors[0],"covered_slots":slots,"expected_helper_sha256":sha(failure.helper),"observed_source_sha256":sha(failure.raw)}
    return r15_edit(failure)

def evaluate_r17(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"];group,entries=groups["AVL"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    records=[]; transitions=[]; winners={}; reason=None
    try:
        old,rec,gen,search=checkpoint(root,pack,group,output/"R16B-history")
        print("CODEAI_R17_SEARCH_REUSED "+json.dumps({"source":search["sha256"],"declarations":43,"slots":5,"old_source_replayed":False,"failed_emission":rec["sha256"]},sort_keys=True),flush=True)
        out=output/"internal-repair"/"R1";out.mkdir(parents=True,exist_ok=False)
        raw,repair=native_helper_repair(root,pack,StageFailure("emitted_coercion",rec,old,None,"",old,out),out,"R17Coercions")
        require(sha(raw)==HISTORY["expected_repair_sha256"],"native emitted repair differs")
        transitions.append(repair)
        feedback={"native_generation":gen,"native_mcp_repair":{"patch":{"expected_sha256":sha(old),"rule":"observed_submodule_map_coercion_explicit_toLinearMap"},"observed_source_sha256":sha(old),"result_sha256":sha(raw)},"R16B_artifact_binding":HISTORY,"internal_transitions":list(transitions)}
        seen={sha(old)}
        for i in range(cfg["max_internal_rounds"]):
            cid="R17A"+str(i)
            require(sha(raw) not in seen,"HOLD_REPEATED_FAILED_SOURCE")
            emitted=emit_candidate(root,pack,output/"native"/cid,feedback,cid,raw)
            require(emitted==raw,"native candidate bytes differ")
            rec,ob,path,log=observe_candidate(root,client,emitted,group["declarations"],output/"AVL"/cid,cid)
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates missing")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AVL.lean").write_bytes(emitted)
                warm.require_exact_source(green/"AVL.lean",rec["sha256"])
                rec["gate_order"].append("output")
                warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"sha256":rec["sha256"],"blob":rec["blob"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AVL"]=rec["sha256"]
                break
            require_full_failure_observation(rec)
            require(len(transitions)<cfg["max_internal_rounds"] and client.calls<client.codeai_mcp_limit and time.monotonic()<client.codeai_deadline,"HOLD_REPAIR_BUDGET")
            seen.add(sha(raw))
            out=output/"internal-repair"/("R"+str(len(transitions)+1));out.mkdir(parents=True,exist_ok=False)
            raw,repair=r15_batch(client,rec,path,raw,out)
            transitions.append(repair)
            feedback["native_mcp_repair"]=repair
            feedback["internal_transitions"]=list(transitions)
            warm.write_json(output/"internal-transitions.json",transitions)
        if not winners: raise ValueError("HOLD_FINAL_PROOF_REPAIR_BUDGET")
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"internal_repair_transitions":transitions,"internal_repair_count":len(transitions),"elapsed_candidate_seconds":round(time.monotonic()-start,3),"internal_loop_obstruction":reason,"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

def host_r17():
    root=Path.cwd();pack=json.loads((P15.parent.parent/"codeai-r14-full-evaluation-v1/pack-r14.json").read_text())
    group=pack["groups"][0]
    old,rec,gen,search=checkpoint(root,pack,group)
    e=diagnostic_helper_edit(StageFailure("emitted_coercion",rec,old,None,"",old,None))
    require(e["covered_slots"]==["left_fixed","right_fixed"] and sha(e["new_text"])==HISTORY["expected_repair_sha256"],"host repair mismatch")
    print("CODEAI_R17_HOST_REGRESSION PASS: verified artifact bytes, exact successful search and complete failed emission; two explicit coercions; unchanged target; not Lean certification.",flush=True)

if "--r17-host-regression" in sys.argv:
    host_r17()
else:
    warm.evaluate=evaluate_r17
    raise SystemExit(warm.main())
