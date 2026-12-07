#!/usr/bin/env python3
"""Exact authored AXT R1 candidate; inherited full-source MCP-first gate."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37AXT_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"AXTNativeR1"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AXT"'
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
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="bc08ea53df3496dcdb525a454f84f077ab89776b"
    assert len(candidate.splitlines())==565 and len(group["declarations"])==46
    print("AXT_R1_HOST_REGRESSION_SUCCESS: bounded adapter anchors, transformed Python syntax, candidate and inventory; not Lean certification.",flush=True)
    raise SystemExit(0)
exec(compiled,globals())

def evaluate_axt(root,output,pack,groups,client):
    start=time.monotonic()
    client.codeai_same_source_limit=12
    client.codeai_mcp_limit=24
    client.codeai_deadline=start+5400
    group,entries=groups["AXT"]
    require(len(entries)==1,"one exact candidate required")
    candidate,raw=entries[0]
    require(candidate["id"]=="AXTR1","unexpected candidate ID")
    receipt=json.loads(os.environ["AXS_CACHE_RECEIPT"])
    expect=pack["codeai_repair"]["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"baseline receipt mismatch")
    require(type(receipt["artifact_id"]) is int and receipt["artifact_id"]>0 and re.fullmatch(r"sha256:[0-9a-f]{64}",receipt["artifact_digest"]) is not None,"cache archive identity")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AXT"/"AXTR1","AXTR1")
    winners={}
    if rec["status"]==warm.GREEN:
        green=output/"GREEN"
        green.mkdir(exist_ok=False)
        (green/"AXT.lean").write_bytes(raw)
        warm.require_exact_source(green/"AXT.lean",rec["sha256"])
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["AXT"]=rec["sha256"]
        print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":"AXTR1","blob":rec["blob"],"sha256":rec["sha256"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
    else:
        require_full_failure_observation(rec)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_axt
raise SystemExit(warm.main())
