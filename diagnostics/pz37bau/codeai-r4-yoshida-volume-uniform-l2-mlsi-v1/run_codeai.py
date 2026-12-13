#!/usr/bin/env python3
"""Observation-bound BAU full-source volume-uniform entropy tensorization candidate; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAU_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BAUNativeR4"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAU"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAU_REQUIRED_AXIOMS",{})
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

def evaluate_bau(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    receipt=json.loads(os.environ["BAT_CACHE_RECEIPT"])
    expected=cfg["baseline_ci"]
    pin=cfg["bat_parent"]
    require(all(receipt[k]==expected[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"bat-parent-replay.json").read_text())
    require(parent["canonical"]==pack["baseline_commit"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"],"exact BAT parent binding")
    require(parent["sandbox_verified"] and parent["independent_verified"] and parent["publication_verified"] and parent["historical_actual_archives_rechecked"],"all BAT parent and history gates")
    require(all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact historical receipt bytes")
    replay=json.loads((output/"bas-r1-infrastructure-replay.json").read_text())
    failure=cfg["bas_r1_infrastructure"]
    require(replay["head"]==failure["head"] and replay["run"]==failure["run"] and replay["job"]==failure["job"] and replay["proof_observed"] is False and replay["candidate_blob"]==failure["candidate_blob"] and replay["full_files"]==68 and replay["historical_receipts_rechecked"]==64,"exact BAS R1 failure replay")
    require(len(pin["historical_receipts"])==67,"complete historical receipt inventory")
    failure=cfg["bau_r1_infrastructure"]
    replay=json.loads((output/"bau-r1-infrastructure-replay.json").read_text())
    require(replay["head"]==failure["head"] and replay["run"]==failure["run"] and replay["job"]==failure["job"] and replay["proof_observed"] is False and replay["candidate_blob"]==failure["candidate_blob"] and replay["correct_publication_run"]==cfg["baseline_ci"]["run_id"] and replay["artifact_count"]==0,"exact BAU R1 failure replay")
    transport=cfg["bau_r2_transport"]
    r2=json.loads((output/"bau-r2-transport-replay.json").read_text())
    require(r2["head"]==transport["head"] and r2["run"]==transport["run"] and r2["job"]==transport["job"] and r2["proof_observed"] is False and r2["candidate_blob"]==transport["candidate_blob"] and r2["full_files"]==4 and r2["compact_files"]==5 and r2["prior_receipts_rechecked"]==2,"exact BAU R2 transport replay")
    r3pin=cfg["bau_r3_lean_failure"]
    r3=json.loads((output/"bau-r3-lean-failure-replay.json").read_text())
    require(r3["head"]==r3pin["head"] and r3["run"]==r3pin["run"] and r3["job"]==r3pin["job"] and r3["candidate_blob"]==r3pin["candidate_blob"] and r3["repaired_candidate_blob"]==r3pin["repaired_candidate_blob"] and r3["full_files"]==83 and r3["compact_files"]==84 and r3["history_count"]==67 and r3["prior_extra_count"]==3 and r3["protected_axioms"]==r3pin["protected_axioms"] and r3["observed_errors"]==1 and r3["obstructed_declarations"]==4 and r3["direct_called"] is False,"exact BAU R3 Lean obstruction replay")
    globals()["BAU_REQUIRED_AXIOMS"]=r3pin["protected_axioms"]
    group,entries=groups["BAU"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(warm.blob(raw)==group["candidates"][0]["blob"],"fixed candidate source")
    decl=group["declarations"]
    require(len(decl)==7,"complete declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAU"/"BAUR4A0","BAUR4A0")
    cov=rec.get("full_source_evaluation",{})
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered strict gate")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(set(row["axioms"])=={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard exact sets")
            rows={row["name"]:row["axioms"] for row in c["rows"]}
            require(all(rows.get(k)==v for k,v in r3pin["protected_axioms"].items()),"protected R3 exact axiom inventory")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAU.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAU.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAU"]=sha(raw)
    else:
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"coverage":cov,"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_bau
raise SystemExit(warm.main())
