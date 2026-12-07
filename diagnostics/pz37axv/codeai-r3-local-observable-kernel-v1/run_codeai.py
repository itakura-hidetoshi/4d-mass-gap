#!/usr/bin/env python3
"""Exact authored AXV R1 candidate; inherited full-source MCP-first gate."""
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
new_path='"AXVNativeR3"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AXV"'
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
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="e1801ae56eeea1fdc3eecbdecd7695fde73a043c"
    assert len(candidate.splitlines())==368 and len(group["declarations"])==31
    print("AXV_R3_HOST_REGRESSION_SUCCESS: bounded adapter anchors, transformed Python syntax, candidate and inventory; not Lean certification.",flush=True)
    raise SystemExit(0)
exec(compiled,globals())


def evaluate_axv(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order policy mismatch")
    group,entries=groups["AXV"]
    require(len(entries)==1 and entries[0][0]["id"]=="AXVR3Seed","one exact seed required")
    entry,seed=entries[0]
    receipt=json.loads(os.environ["AXU_CACHE_RECEIPT"])
    expect=cfg["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"baseline receipt mismatch")
    require(type(receipt["artifact_id"]) is int and receipt["artifact_id"]>0 and re.fullmatch(r"sha256:[0-9a-f]{64}",receipt["artifact_digest"]) is not None,"cache archive identity")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    prior=json.loads((output/"prior-r1-terminal.json").read_text())
    require(prior["status"]=="SUCCESS" and prior["new_blob"]==warm.blob(seed) and prior["new_sha256"]==sha(seed),"R1 repair binding")
    records=[]; transitions=[]; winners={}; reason=None; seen=set(); preserved=dict(prior["preserve_axioms"])
    raw=seed
    print("AXV_CODEAI_INTERNAL_BUDGET "+json.dumps({"max_candidates":cfg["max_candidate_evaluations"],"max_mcp_calls":client.codeai_mcp_limit,"max_wall_seconds":cfg["max_wall_seconds"]},sort_keys=True),flush=True)
    try:
        for attempt in range(cfg["max_candidate_evaluations"]):
            require(time.monotonic()<client.codeai_deadline and client.calls<client.codeai_mcp_limit,"HOLD_REPAIR_BUDGET")
            key=sha(raw)
            require(key not in seen,"HOLD_REPEATED_SOURCE")
            seen.add(key)
            require(warm.source_contract(raw.decode())==warm.source_contract(seed.decode()),"target contract changed")
            require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",raw.decode()),"forbidden proof construct")
            cid="AXVR3A"+str(attempt)
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AXV"/cid,cid)
            records.append(rec)
            warm.write_json(output/"internal-candidate-records.json",records)
            cov=rec.get("full_source_evaluation")
            require(isinstance(cov,dict) and cov.get("complete") is True and cov.get("source_sha256")==key,"HOLD incomplete source observation")
            good={x["name"]:x["axioms"] for x in cov["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(all(good.get(k)==v for k,v in preserved.items()),"HOLD earlier successful declaration or axiom set lost")
            preserved.update(good)
            warm.write_json(output/"observed-axiom-preservation.json",{"status":"observed","candidate":cid,"matched":len(preserved),"axioms":preserved,"source_sha256":key})
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==cfg["internal_gate_order"][:2],"gate order")
                for gate in ("full_source_evaluation","direct_full_source_evaluation"):
                    now={x["name"]:x["axioms"] for x in rec[gate]["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
                    require(len(now)==31 and all(now.get(n)==a for n,a in preserved.items()),"full exact axiom preservation")
                green=output/"GREEN";green.mkdir(exist_ok=False)
                (green/"AXV.lean").write_bytes(raw)
                warm.require_exact_source(green/"AXV.lean",rec["sha256"])
                rec["gate_order"].append("output");warm.write_json(green/"receipt.json",rec)
                winners["AXV"]=rec["sha256"]
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,"blob":rec["blob"],"sha256":rec["sha256"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                break
            require_full_failure_observation(rec)
            if attempt+1>=cfg["max_candidate_evaluations"]:
                reason="HOLD: candidate evaluation budget exhausted";break
            out=output/"internal-repair"/("R"+str(attempt+1));out.mkdir(parents=True,exist_ok=False)
            patched,repair=native_proof_repair(client,rec,path,raw,out)
            require(sha(patched) not in seen and warm.source_contract(patched.decode())==warm.source_contract(seed.decode()),"HOLD repeated or changed contract")
            transitions.append({"origin":"pinned_native_proof_repair","prior_candidate":cid,"repair":repair,"prior_sha256":key,"new_sha256":sha(patched),"new_blob":warm.blob(patched),"selection_is_not_certification":True})
            warm.write_json(output/"internal-transitions.json",transitions)
            raw=patched
    except Exception as exc:
        reason="HOLD: "+type(exc).__name__+": "+str(exc)[:2000]
        warm.write_json(output/"internal-obstruction.json",{"reason":reason,"transitions":transitions})
    if not winners and reason is None: reason="HOLD: no admitted GREEN candidate"
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":records,"winners":winners,"internal_repair_transitions":transitions,"internal_loop_obstruction":reason,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_axv
raise SystemExit(warm.main())
