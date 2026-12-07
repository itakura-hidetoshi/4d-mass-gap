#!/usr/bin/env python3
"""Exact authored AXU R3 candidate (R2 Lean bytes unchanged); inherited full-source MCP-first gate."""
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
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37AXU_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
old_path='"AVLNativeR14"/cid/"Candidate.lean"'
new_path='"AXUNativeR3"/cid/"Candidate.lean"'
old_group='rec={"group":"AVL"'
new_group='rec={"group":"AXU"'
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
    assert hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()==entry["blob"]=="b1c4f942ad8a3da72350c6ed5f400a47c156612c"
    assert len(candidate.splitlines())==561 and len(group["declarations"])==42
    print("AXU_R3_HOST_REGRESSION_SUCCESS: bounded adapter anchors, transformed Python syntax, candidate and inventory; not Lean certification.",flush=True)
    raise SystemExit(0)
exec(compiled,globals())

def evaluate_axu(root,output,pack,groups,client):
    start=time.monotonic()
    client.codeai_same_source_limit=12
    client.codeai_mcp_limit=24
    client.codeai_deadline=start+5400
    group,entries=groups["AXU"]
    require(len(entries)==1,"one exact candidate required")
    candidate,raw=entries[0]
    require(candidate["id"]=="AXUR3","unexpected candidate ID")
    receipt=json.loads(os.environ["AXT_CACHE_RECEIPT"])
    expect=pack["codeai_repair"]["baseline_ci"]
    require(all(receipt[k]==expect[k] for k in ("run_id","head_sha","job_id","conclusion","publication")),"baseline receipt mismatch")
    require(type(receipt["artifact_id"]) is int and receipt["artifact_id"]>0 and re.fullmatch(r"sha256:[0-9a-f]{64}",receipt["artifact_digest"]) is not None,"cache archive identity")
    warm.write_json(output/"baseline-cache-receipt.json",{"runtime":receipt})
    rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],output/"AXU"/"AXUR3","AXUR3")
    winners={}
    if rec["status"]==warm.GREEN:
        prior=json.loads((output/"prior-r1-terminal-failure.json").read_text())
        require(prior["status"]=="SUCCESS" and prior["new_blob"]==rec["blob"],"prior repair binding")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            now={row["name"]:row["axioms"] for row in rec[key]["rows"] if row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(len(now)==42 and len(prior["good_axioms"])==27 and all(now.get(name)==ax for name,ax in prior["good_axioms"].items()),"R1 exact successful axiom sets not preserved")
        warm.write_json(output/"r1-axiom-preservation.json",{"status":"SUCCESS","matched":27,"prior":prior["good_axioms"],"source_sha256":rec["sha256"]})
        green=output/"GREEN"
        green.mkdir(exist_ok=False)
        (green/"AXU.lean").write_bytes(raw)
        warm.require_exact_source(green/"AXU.lean",rec["sha256"])
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["AXU"]=rec["sha256"]
        print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":"AXUR3","blob":rec["blob"],"sha256":rec["sha256"],"gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
    else:
        require_full_failure_observation(rec)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_axu
raise SystemExit(warm.main())
