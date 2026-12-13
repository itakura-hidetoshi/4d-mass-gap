#!/usr/bin/env python3
"""Observation-bound BAP full-source random-scan entropy convexity candidate; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAP_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BAPNativeR4"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAP"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAP_REQUIRED_AXIOMS",{})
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
exec(compiled,globals())

def evaluate_bap(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    receipt=json.loads(os.environ["BAO_CACHE_RECEIPT"])
    expected=cfg["baseline_ci"]
    require(all(receipt[k]==expected[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"bao-parent-replay.json").read_text())
    pin=cfg["bao_parent"]
    require(parent["canonical"]==pack["baseline_commit"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"],"BAO parent binding")
    require(parent["historical_actual_archives_rechecked"] and parent["historical_receipts"]==pin["historical_receipts"],"exact historical replay")
    require(all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact historical receipt bytes")
    require(parent["sandbox_verified"] and parent["independent_verified"] and parent["publication_verified"],"all parent gates")
    prior=cfg["bap_r1_failure"]
    fail=json.loads((output/"bap-r1-failure-replay.json").read_text())
    require(fail["head"]==prior["head"] and fail["run"]==prior["run"] and fail["job"]==prior["job"],"exact BAP R1 failure replay")
    require(fail["old_source_sha256"]==prior["source_sha256"] and fail["repaired_blob"]==prior["repaired_blob"] and fail["protected_axioms"]==prior["protected_axioms"],"exact repair binding")
    require(fail["complete_terminal_real_mcp"] and fail["historical_receipts_rechecked"]==52 and fail["errors"]==20 and fail["warnings"]==1 and fail["header_contract_preserved"],"R1 replay classification")
    infra=cfg["bap_r2_infrastructure"]
    replay=json.loads((output/"bap-r2-infrastructure-replay.json").read_text())
    require(replay["head"]==infra["head"] and replay["run"]==infra["run"] and replay["job"]==infra["job"],"exact R2 infrastructure replay")
    require(replay["classification"]==infra["classification"] and replay["full_files"]==57 and replay["compact_files"]==58 and replay["unchanged_replayed_files"]==55 and replay["historical_receipts_rechecked"]==52,"R2 evidence inventory")
    require(replay["candidate_blob"]==infra["candidate_blob"]==prior["repaired_blob"] and replay["candidate_sha256"]==fail["repaired_sha256"] and replay["proof_observed"] is False,"unchanged untested R2 candidate")
    require(replay["corrected_r1_audit_blob"]==infra["corrected_r1_audit_blob"] and replay["corrected_r1_replay_success"] is True,"exact corrected R1 replay")
    last=cfg["bap_r3_warning"]
    warning=json.loads((output/"bap-r3-warning-replay.json").read_text())
    require(warning["head"]==last["head"] and warning["run"]==last["run"] and warning["job"]==last["job"],"exact R3 warning replay")
    require(warning["complete_terminal_real_mcp"] and warning["errors"]==0 and warning["warnings"]==2 and warning["historical_receipts_rechecked"]==55 and warning["full_files"]==68 and warning["compact_files"]==69 and warning["header_contract_preserved"],"R3 warning classification")
    require(warning["old_source_sha256"]==last["source_sha256"]==fail["repaired_sha256"] and warning["old_blob"]==last["source_blob"]==prior["repaired_blob"] and warning["protected_axioms"]==last["protected_axioms"],"exact R3 source and axioms")
    globals()["BAP_REQUIRED_AXIOMS"]=last["protected_axioms"]
    group,entries=groups["BAP"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(warm.blob(raw)==group["candidates"][0]["blob"]==last["repaired_blob"]==warning["repaired_blob"] and sha(raw)==last["repaired_sha256"]==warning["repaired_sha256"],"exact R4 repaired candidate bytes")
    decl=group["declarations"]
    require(len(decl)==10,"complete declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAP"/"BAPR4A0","BAPR4A0")
    cov=rec.get("full_source_evaluation",{})
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered strict gate")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(set(row["axioms"])=={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard exact sets")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAP.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAP.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAP"]=sha(raw)
    else:
        # Do not use partial observations to authorize edits. Retain all rows for the next repair.
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"coverage":cov,"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_bap
raise SystemExit(warm.main())
