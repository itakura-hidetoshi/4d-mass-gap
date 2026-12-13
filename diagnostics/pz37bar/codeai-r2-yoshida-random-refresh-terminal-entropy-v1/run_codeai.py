#!/usr/bin/env python3
"""Observation-bound BAR full-source random-refresh path entropy candidate; strict full-source MCP gate before direct Lean."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAR_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"BARNativeR2"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"BAR"'
assert block.count(old_path)==1 and block.count(old_group)==1
block=block.replace(old_path,new_path,1).replace(old_group,new_group,1)
src=src[:start]+block+src[end:]
assert src.count('"AVLNativeR14"/cid/"Goal.lean"')==1
# Strengthen the inherited MCP gate before any direct Lean invocation.
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            required=globals().get("BAR_REQUIRED_AXIOMS",{})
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

def evaluate_bar(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    receipt=json.loads(os.environ["BAQ_CACHE_RECEIPT"])
    expected=cfg["baseline_ci"]
    require(all(receipt[k]==expected[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"parent receipt mismatch")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    parent=json.loads((output/"baq-parent-replay.json").read_text())
    pin=cfg["baq_parent"]
    require(parent["canonical"]==pack["baseline_commit"] and parent["source_blob"]==pin["source_blob"] and parent["source_sha256"]==pin["source_sha256"],"exact BAQ parent binding")
    require(parent["sandbox_verified"] and parent["independent_verified"] and parent["publication_verified"] and parent["historical_actual_archives_rechecked"],"all BAQ parent and history gates")
    require(all(sha((output/n).read_bytes())==h for n,h in {**cfg["bap_parent"]["historical_receipts"],**pin["historical_extra"]}.items()),"exact historical receipt bytes")
    globals()["BAR_REQUIRED_AXIOMS"]={}
    group,entries=groups["BAR"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    infra=cfg["bar_r1_infrastructure"]
    replay=json.loads((output/"bar-r1-infrastructure-replay.json").read_text())
    require(replay["head"]==infra["head"] and replay["run"]==infra["run"] and replay["job"]==infra["job"] and replay["classification"]==infra["classification"] and replay["proof_observed"] is False and replay["full_files"]==2 and replay["compact_files"]==3,"exact BAR R1 pre-proof failure replay")
    require(warm.blob(raw)==group["candidates"][0]["blob"]==infra["candidate_blob"]==replay["candidate_blob"] and sha(raw)==replay["candidate_sha256"],"unchanged BAR R1 source bytes")
    decl=group["declarations"]
    require(len(decl)==8,"complete declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAR"/"BARR2A0","BARR2A0")
    cov=rec.get("full_source_evaluation",{})
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered strict gate")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(set(row["axioms"])=={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard exact sets")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAR.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAR.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAR"]=sha(raw)
    else:
        # Do not use partial observations to authorize edits. Retain all rows for the next repair.
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"coverage":cov,"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_bar
raise SystemExit(warm.main())
