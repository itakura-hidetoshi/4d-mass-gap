#!/usr/bin/env python3
"""Observation-bound BAW full-source volume-uniform entropy tensorization candidate; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAW_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BAWNativeR3"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAW"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAW_REQUIRED_AXIOMS",{})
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

def evaluate_baw(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    receipt=json.loads(os.environ["BAV_CACHE_RECEIPT"])
    expected=cfg["baseline_ci"]
    pin=cfg["bav_parent"]
    require(all(receipt[k]==expected[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"bav-parent-replay.json").read_text())
    require(parent["canonical"]==pack["baseline_commit"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"],"exact BAV parent binding")
    require(parent["sandbox_verified"] and parent["independent_verified"] and parent["publication_verified"] and parent["historical_actual_archives_rechecked"],"all BAV parent and history gates")
    require(len(pin["historical_receipts"])==72 and all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact 72 historical receipts")
    require(parent["axioms"]==pin["axioms"],"parent axiom preservation")
    failure=cfg["baw_r1_failure"]
    replay=json.loads((output/"baw-r1-lean-failure-replay.json").read_text())
    require(replay["head"]==failure["head"] and replay["run"]==failure["run"] and replay["job"]==failure["job"] and replay["candidate_blob"]==failure["candidate_blob"] and replay["repaired_candidate_blob"]==failure["repaired_candidate_blob"],"exact R1 failure binding")
    require(replay["full_files"]==86 and replay["compact_files"]==87 and replay["history_count"]==72 and replay["errors"]==8 and replay["warnings"]==2 and replay["obstructed_declarations"]==4 and replay["direct_called"] is False and replay["protected_axioms"]==failure["protected_axioms"],"complete R1 failure evidence")
    r2=cfg["baw_r2_failure"]
    r2replay=json.loads((output/"baw-r2-lean-failure-replay.json").read_text())
    require(r2replay["head"]==r2["head"] and r2replay["run"]==r2["run"] and r2replay["job"]==r2["job"] and r2replay["candidate_blob"]==r2["candidate_blob"] and r2replay["repaired_candidate_blob"]==r2["repaired_candidate_blob"],"exact R2 failure binding")
    require(r2replay["full_files"]==87 and r2replay["compact_files"]==88 and r2replay["history_count"]==72 and r2replay["errors"]==1 and r2replay["warnings"]==0 and r2replay["obstructed_declarations"]==3 and r2replay["direct_called"] is False and r2replay["protected_axioms"]==r2["protected_axioms"],"complete R2 failure evidence")
    require(all(r2["protected_axioms"].get(k)==v for k,v in failure["protected_axioms"].items()),"R1 observations retained")
    globals()["BAW_REQUIRED_AXIOMS"]=r2["protected_axioms"]
    group,entries=groups["BAW"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(warm.blob(raw)==group["candidates"][0]["blob"],"fixed candidate source")
    decl=group["declarations"]
    require(len(decl)==7,"complete declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAW"/"BAWR3A0","BAWR3A0")
    cov=rec.get("full_source_evaluation",{})
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered strict gate")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(set(row["axioms"])=={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard exact sets")
            rows={row["name"]:row["axioms"] for row in c["rows"]}
            require(all(rows.get(k)==v for k,v in r2["protected_axioms"].items()),"protected R1/R2 axiom inventory")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAW.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAW.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAW"]=sha(raw)
    else:
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"coverage":cov,"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_baw
raise SystemExit(warm.main())
