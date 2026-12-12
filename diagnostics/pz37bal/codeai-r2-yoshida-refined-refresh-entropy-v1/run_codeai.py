#!/usr/bin/env python3
"""Observation-bound BAL full-source repair search; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAL_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BALNativeR2"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAL"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAL_REQUIRED_AXIOMS",{})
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

def evaluate_bal(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    receipt=json.loads(os.environ["BAK_CACHE_RECEIPT"])
    expected=cfg["baseline_ci"]
    require(all(receipt[k]==expected[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"bak-parent-replay.json").read_text())
    pin=cfg["parent_sandbox"]
    require(parent["canonical"]==pack["baseline_commit"] and parent["sandbox_digest"]==pin["digest"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"] and parent["independent_digest"]==expected["independent_digest"] and parent["axiom_count"]==9 and parent["verified_files"]==8 and parent["full_index_verified"]==58 and parent["compact_files_verified"]==58,"BAK exact parent evidence mismatch")
    require(parent["historical_actual_archives_rechecked"] and parent["historical_receipts"]==pin["historical_receipts"],"exact historical audit replay")
    require(all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact historical receipts")
    failure=json.loads((output/"bal-r1-failure-replay.json").read_text())
    pin2=cfg["bal_r1_failure"]
    require(failure["schema"]=="BAL_R1_WARNING_REPLAY_V1" and failure["head"]==pin2["head"] and failure["failed_run"]==pin2["run"] and failure["failed_job"]==pin2["job"] and failure["canonical"]==pack["baseline_commit"],"BAL R1 replay binding")
    require(failure["full_digest"]==pin2["full_original"]["digest"] and failure["compact_digest"]==pin2["compact"]["digest"] and failure["full_index_verified"]==failure["compact_files_verified"]==55,"BAL R1 actual archive replay")
    require(failure["complete_terminal_real_mcp"] and failure["declarations"]==4 and failure["errors"]==0 and failure["warnings"]==10 and failure["failed_sorryAx_rows"]==0 and not failure["direct_lean_called"],"BAL R1 warning-only obstruction")
    require(failure["protected_axioms"]==pin2["protected_axioms"] and failure["historical_receipts"]==pin2["historical_receipts"] and failure["historical_actual_archives_rechecked"] and failure["proof_only_repairs"]==7 and failure["theorem_contract_preserved"] and not failure["current_candidate_lean_certified"],"BAL exact repair and historical scope")
    globals()["BAL_REQUIRED_AXIOMS"]=failure["protected_axioms"]
    group,entries=groups["BAL"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(sha(raw)==pin2["repaired_source_sha256"]==failure["new_source_sha256"],"exact repaired candidate")
    decl=group["declarations"]
    require(len(decl)==4,"complete declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAL"/"BALR2A0","BALR2A0")
    cov=rec.get("full_source_evaluation",{})
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered strict gate")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(set(row["axioms"])=={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard exact sets")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAL.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAL.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAL"]=sha(raw)
    else:
        # Do not use partial observations to authorize edits. Retain all rows for R2.
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"coverage":cov,"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_bal
raise SystemExit(warm.main())
