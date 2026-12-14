#!/usr/bin/env python3
"""Focused BAX exact-source candidate, with pinned R14 full observation first."""
import hashlib,json,os,time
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BAX_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
assert block.count('"AVLNativeR14"/cid/"Candidate.lean"')==1
assert block.count('rec={"group":"AVL"')==1
block=block.replace('"AVLNativeR14"/cid/"Candidate.lean"','"BAXNativeR2"/cid/"Candidate.lean"',1).replace('rec={"group":"AVL"','rec={"group":"BAX"',1)
src=src[:start]+block+src[end:]
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            require(coverage.get("complete") is True and coverage.get("terminal") is True and coverage.get("accounted_declarations")==len(decl) and not coverage.get("all_diagnostics"),"MCP complete diagnostic gate")
            observed_rows={r["name"]:r["axioms"] for r in coverage["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(len(observed_rows)==len(decl) and all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in observed_rows.values()),"MCP standard axiom gate")
            rec["mcp_gate"]="SUCCESS"
''',1)
exec(compile(src,str(R14),"exec"),globals())

def evaluate_bax(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    parent=json.loads((output/"baw-parent-reobservation.json").read_text())
    require(parent["canonical"]==pack["baseline_commit"] and parent["receipt_sha256"]==cfg["baseline_ci"]["receipt_sha256"] and parent["actual_archive_checked"] is True,"parent observation binding")
    replay=json.loads((output/"bax-r1-obstruction-replay.json").read_text())
    require(replay["head"]==cfg["r1_obstruction"]["head"] and replay["zip_sha256"]==cfg["r1_obstruction"]["zip_sha256"] and replay["verified"] is True and replay["direct_called"] is False,"fixed R1 failure replay")
    ready=json.loads((output/"canonical-dependency-prebuild.json").read_text())
    require(ready["canonical"]==pack["baseline_commit"] and ready["completed"] is True and ready["candidate_evaluated"] is False,"canonical dependency prebuild gate")
    group,entries=groups["BAX"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(warm.blob(raw)==group["candidates"][0]["blob"],"fixed source")
    decl=group["declarations"]
    require(len(decl)==7,"declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BAX"/"BAXR2A0","BAXR2A0")
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and set(row["axioms"])<={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard axiom sets")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BAX.lean").write_bytes(raw)
        warm.require_exact_source(green/"BAX.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BAX"]=sha(raw)
    else:
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_bax
raise SystemExit(warm.main())
