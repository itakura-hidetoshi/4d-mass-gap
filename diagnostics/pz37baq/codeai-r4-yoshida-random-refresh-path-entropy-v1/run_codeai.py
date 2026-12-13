#!/usr/bin/env python3
"""Observation-bound BAQ full-source random-refresh path entropy candidate; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAQ_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BAQNativeR4"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAQ"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAQ_REQUIRED_AXIOMS",{})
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

def evaluate_baq(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    receipt=json.loads(os.environ["BAP_CACHE_RECEIPT"])
    expected=cfg["baseline_ci"]
    require(all(receipt[k]==expected[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"bap-parent-replay.json").read_text())
    pin=cfg["bap_parent"]
    require(parent["canonical"]==pack["baseline_commit"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"],"BAP parent binding")
    require(parent["historical_actual_archives_rechecked"] and parent["historical_receipts"]==pin["historical_receipts"],"exact historical replay")
    require(all(sha((output/n).read_bytes())==h for n,h in pin["historical_receipts"].items()),"exact historical receipt bytes")
    require(parent["sandbox_verified"] and parent["independent_verified"] and parent["publication_verified"],"all parent gates")
    infra=cfg["baq_r1_infrastructure"]
    replay=json.loads((output/"baq-r1-infrastructure-replay.json").read_text())
    require(replay["head"]==infra["head"] and replay["run"]==infra["run"] and replay["job"]==infra["job"] and replay["classification"]==infra["classification"],"exact BAQ R1 infrastructure replay")
    require(replay["proof_observed"] is False and replay["full_files"]==2 and replay["compact_files"]==3 and replay["restored_pack_blob"]==infra["restored_pack_blob"] and replay["restored_source_blob"]==infra["restored_source_blob"] and replay["candidate_blob"]==infra["candidate_blob"],"R1 infrastructure evidence and exact restored root")
    prior=cfg["baq_r2_failure"]
    audit=json.loads((output/"baq-r2-failure-replay.json").read_text())
    require(audit["head"]==prior["head"] and audit["run"]==prior["run"] and audit["job"]==prior["job"] and audit["full_files"]==73 and audit["compact_files"]==74 and audit["required_axioms"]==prior["required_axioms"],"exact BAQ R2 failure replay")
    prior3=cfg["baq_r3_failure"]
    audit3=json.loads((output/"baq-r3-failure-replay.json").read_text())
    require(audit3["head"]==prior3["head"] and audit3["run"]==prior3["run"] and audit3["job"]==prior3["job"] and audit3["full_files"]==74 and audit3["compact_files"]==75 and audit3["required_axioms"]==prior3["required_axioms"]==prior["required_axioms"] and audit3["r2_replay_exact"],"exact BAQ R3 failure replay")
    globals()["BAQ_REQUIRED_AXIOMS"]=prior3["required_axioms"]
    group,entries=groups["BAQ"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(warm.blob(raw)==group["candidates"][0]["blob"]==prior3["new_candidate_blob"]==audit3["new_candidate_blob"] and sha(raw)==prior3["new_candidate_sha256"]==audit3["new_candidate_sha256"],"exact five-site repair candidate bytes")
    decl=group["declarations"]
    require(len(decl)==6,"complete declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAQ"/"BAQR4A0","BAQR4A0")
    cov=rec.get("full_source_evaluation",{})
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered strict gate")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(set(row["axioms"])=={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard exact sets")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAQ.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAQ.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAQ"]=sha(raw)
    else:
        # Do not use partial observations to authorize edits. Retain all rows for the next repair.
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"coverage":cov,"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_baq
raise SystemExit(warm.main())
