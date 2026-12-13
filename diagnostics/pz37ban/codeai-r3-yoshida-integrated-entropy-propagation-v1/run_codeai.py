#!/usr/bin/env python3
"""Observation-bound BAN full-source repair search; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAN_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BANNativeR3"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAN"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAN_REQUIRED_AXIOMS",{})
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

def evaluate_ban(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    receipt=json.loads(os.environ["BAM_CACHE_RECEIPT"])
    expected=cfg["baseline_ci"]
    require(all(receipt[k]==expected[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"bam-parent-replay.json").read_text())
    pin=cfg["parent_sandbox"]
    require(parent["canonical"]==pack["baseline_commit"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"],"BAM parent binding")
    require(parent["historical_actual_archives_rechecked"] and parent["historical_receipts"]==pin["historical_receipts"],"exact historical replay")
    require(all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact historical receipt bytes")
    require(parent["sandbox_verified"] and parent["independent_verified"] and parent["publication_verified"],"all parent gates")
    prior=cfg["ban_r2_failure"]
    failure=json.loads((output/"ban-r2-failure-replay.json").read_text())
    require(failure["head"]==prior["head"] and failure["failed_run"]==prior["run"] and failure["failed_job"]==prior["job"],"exact R2 failure binding")
    require(failure["complete_terminal_real_mcp"] and failure["header_contract_preserved"] and failure["errors"]==16 and failure["warnings"]==0,"exact R2 classification")
    require(failure["historical_actual_archives_rechecked"] and failure["historical_receipts"]==prior["historical_receipts"],"R2 replay history")
    require(all(sha((output/n).read_bytes())==h for n,h in prior["historical_receipts"].items()),"R2 historical bytes")
    globals()["BAN_REQUIRED_AXIOMS"]=prior["protected_axioms"]
    group,entries=groups["BAN"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(sha(raw)==prior["repaired_source_sha256"]==failure["new_source_sha256"],"exact repaired candidate")
    decl=group["declarations"]
    require(len(decl)==6,"complete declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAN"/"BANR3A0","BANR3A0")
    cov=rec.get("full_source_evaluation",{})
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered strict gate")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(set(row["axioms"])=={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard exact sets")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAN.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAN.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAN"]=sha(raw)
    else:
        # Do not use partial observations to authorize edits. Retain all rows for the next repair.
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"coverage":cov,"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_ban
raise SystemExit(warm.main())
