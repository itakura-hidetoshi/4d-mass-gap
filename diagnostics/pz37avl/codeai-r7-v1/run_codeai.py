#!/usr/bin/env python3
"""Run pinned KuuOS native structured-edit candidate synthesis before Lean.
Authored strategy is deterministic input, not live provider inference.
Direct Lean and real MCP are internal observations, feeding bounded native repair.
Only byte-exact native patch output is tested; no old failed-candidate rerun.
"""
from dataclasses import asdict
import hashlib
import json
import os
import re
from pathlib import Path
import signal
import subprocess
import sys
import time
import uuid

ROOT = Path.cwd().resolve()
sys.path.insert(0, str(ROOT / "scripts"))
import lean_warm_sandbox_v1 as warm
sys.path.insert(0, str(ROOT / "_codeai_pinned"))
from runtime import kuuos_codeai_intent_repository_observation_envelope_v0_1 as obs
from runtime import kuuos_codeai_candidate_patch_envelope_v0_1 as patch
from runtime import kuuos_codeai_autonomous_structured_edit_synthesis_v0_1 as synth
from runtime.kuuos_codeai_autonomous_structured_edit_types_v0_1 import canonical_text
from runtime.kuuos_codeai_autonomous_unified_diff_candidates_v0_1 import render_unified_diff

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def sha(raw):
    return hashlib.sha256(raw.encode() if isinstance(raw,str) else raw).hexdigest()

def emit_candidate(root, pack, output, feedback, cid, strategy=None):
    cfg = pack["codeai_repair"]
    ctx = warm.snapshot(root, pack)
    require(pack["codeai_pin"] == warm.PIN, "pin changed")
    require(cfg["baseline_ci"]["head_sha"] == pack["baseline_commit"], "parent binding differs")
    require(cfg["baseline_ci"]["conclusion"] == "success", "parent not certified")
    raw = (root / cfg["failed_source"]).read_bytes()
    require(warm.blob(raw) == cfg["failed_source_blob"], "old source differs")
    failure = json.loads((root / cfg["failed_receipt"]).read_text())
    rec = failure["summary"]["records"][0]
    require(rec["status"] == "DIRECT_FAILED" and rec["complete"] is True, "no terminal failure")
    require(rec["blob"] == warm.blob(raw) and rec["sha256"] == sha(raw), "failed source mismatch")
    require(failure["canonical_head"] == pack["baseline_commit"], "failure parent changed")
    require(failure["source_head"] == rec["source_head"], "failure head mismatch")
    prior_native = failure["native_emission"]
    require(prior_native["native_status"] == "ready" and
            prior_native["candidate_blob"] == warm.blob(raw) and
            prior_native["candidate_sha256"] == sha(raw),
            "prior native CodeAI output differs from failed Lean input")
    require(re.fullmatch(r"sha256:[0-9a-f]{64}", failure["artifact_digest"]) is not None,
            "artifact metadata digest is missing")
    candidate = (root / cfg["candidate_path"]).read_bytes() if strategy is None else strategy
    if strategy is None:
        require(warm.blob(candidate) == cfg["candidate_blob"], "strategy blob mismatch")
    else:
        require(feedback.get("native_mcp_patch") is not None, "no observed native tactic patch")
        require(warm.source_contract(candidate.decode()) ==
                warm.source_contract((root / cfg["candidate_path"]).read_text()),
                "runtime proof contract differs")
    require(set(cfg["prior_decl"]) <= set(pack["groups"][0]["declarations"]), "audit declaration lost")
    proof = candidate.decode("utf-8")
    require(canonical_text(proof), "noncanonical candidate")
    native_files = {k:v for k,v in ctx.items() if canonical_text(v)}
    auxiliary = {k:v for k,v in ctx.items() if k not in native_files}
    require(all(k in native_files for k in ("lean-toolchain","lake-manifest.json","lakefile.lean")), "pins not canonical")
    target = cfg["target"]
    require(not (root / target).exists(), "not an append-only target")
    now = int(time.time())
    td = obs.canonical_digest({"lean":ctx["lean-toolchain"],"manifest":ctx["lake-manifest.json"]})
    repair_context = {"terminal_failure":failure,"failed_source_utf8":raw.decode("utf-8"),
                      "read_only_auxiliary_sources":auxiliary,"all_observed_blob_ids":pack["baseline_blobs"],
                      "current_internal_lean_mcp_observations":feedback}
    repair_digest = obs.canonical_digest(repair_context)
    intent_text = ("Repair AVL R6A dependent-type elaboration without altering the original "
                   "AVK synthesis or AVI frame, mathematical obligations, public root, pins or authority. "
                   "Use exact AVK function aliases, explicit natural channel values and actual internal Lean/MCP observations. "
                   "Preserve every R6A audit declaration. Test the emitted source only. "
                   "No prior failed-candidate rerun or live inference.\n"
                   + json.dumps(repair_context, ensure_ascii=False, sort_keys=True, separators=(",",":")))
    intent = obs.seal({
        "intent_id":"PZ37AVL-R7A-local-edge15-repair","source_actor_id":"itakura-hidetoshi",
        "source_channel":"ChatGPT user continuation; request to use KuuOS CodeAI",
        "intent_revision":"r7a-from-observed-r6a",
        "requirements":["Preserve original shared-channel projectors and genuine quotient edge 1--5",
                        "Resolve matrix type elaboration using certified AVK functions and real internal observations",
                        "Feed direct and MCP failure observations into bounded CodeAI repair; verify only new candidates"],
        "assumptions":["AVK canonical cache is independently certified",
                       "R6A source and terminal failure are hash-bound",
                       "Strategy source is authored deterministic input, not live inference"],
        "unresolved_questions":[],
        "preserved_invariants":["same-root","append-only","fixed Lean/mathlib/CodeAI","all previous audit names"],
        "forbidden_changes":["weaken statements","new axioms","disable linter or kernel gates","canonical promotion"],
        "success_criteria":["direct pinned Lean","actual Lean MCP","separate independent CI"],
        "authority_owner_id":"itakura-hidetoshi","intent_created_epoch":now,
        "prior_intent_digests":[],"intent_provenance_confirmed":True
    },obs.INTENT_DIGEST_FIELD)
    observation={k:False for k in obs.REPOSITORY_OBSERVATION_FIELDS}
    observation.update({
        "repository_full_name":"itakura-hidetoshi/4d-mass-gap",
        "source_commit_sha":pack["baseline_commit"],"source_branch":cfg["baseline_branch"],
        "tree_digest":cfg["baseline_tree"],"dependency_lock_digest":sha(ctx["lake-manifest.json"]),
        "toolchain_digest":td,"toolchain_supported":True,
        "observed_paths":sorted(native_files),"unavailable_paths":[],"declared_path_count":len(native_files),
        "baseline_check_digests":[obs.canonical_digest(cfg["baseline_ci"]),repair_digest],
        "baseline_checks_complete":True,"code_owner_scope_digest":obs.canonical_digest({"allowed_new_path":target}),
        "observation_started_epoch":now,"observation_completed_epoch":now,
        "session_id":"avl-r7a-"+uuid.uuid4().hex,"nonce_digest":sha(uuid.uuid4().bytes),
        "prior_session_ids":[],"prior_nonce_digests":[],"prior_observation_digests":[]
    })
    observation=obs.seal(observation,obs.REPOSITORY_OBSERVATION_DIGEST_FIELD)
    op=obs.seal({
        "expected_repository_full_name":"itakura-hidetoshi/4d-mass-gap",
        "expected_source_commit_sha":pack["baseline_commit"],"allowed_source_branches":[cfg["baseline_branch"]],
        "supported_toolchain_digests":[td],"maximum_observed_paths":12,
        "maximum_observation_duration":60,"require_complete_baseline":True,
        "require_code_owner_scope":True,"allow_partial_observation":False
    },obs.POLICY_DIGEST_FIELD)
    src=obs.build_codeai_intent_repository_observation_envelope(
        intent_packet=intent,repository_observation=observation,observation_policy=op)
    output.mkdir(parents=True,exist_ok=True)
    warm.write_json(output/"codeai-observation.json",{"intent":intent,"observation":observation,
        "policy":op,"result":asdict(src),"repair_context_digest":repair_digest,
        "repair_context":repair_context})
    require(src.status=="ready" and src.receipt and src.receipt["codeai_disposition"]=="intent_repository_observation_supported",
            "native observation blocked: "+repr(asdict(src)))
    pp=patch.seal({
        "expected_source_observation_receipt_digest":src.receipt[patch.SOURCE_RECEIPT_DIGEST_FIELD],
        "expected_repository_full_name":"itakura-hidetoshi/4d-mass-gap",
        "expected_source_commit_sha":pack["baseline_commit"],"allowed_patch_formats":["unified_diff"],
        "maximum_patch_bytes":60000,"maximum_changed_paths":1,"allowed_path_prefixes":[target],
        "forbidden_path_prefixes":[],"allow_deletions":False,"allow_renames":False,
        "allow_binary_patches":False,"allow_submodule_patches":False,"allow_mode_changes":False,
        "require_requirement_trace":True,"require_test_plan":True,"allow_evidence_degradation":False,
        "known_risk_labels":["formal_proof"],"handover_risk_labels":[],
        "evaluation_epoch":now,"maximum_candidate_age":3600
    },patch.POLICY_DIGEST_FIELD)
    request=synth.seal({
        "request_id":"AVL-"+cid+"-native-repair","request_revision":cid+"-from-observed-obstruction",
        "intent_text":intent_text,"candidate_count":1,"request_created_epoch":now,
        "requirement_trace_ids":["AVL:actual-AVI-AVK-edge15","AVL:R6A-terminal-type-obstruction",
                                 "AVK:exact-synthesis-index"],
        "test_plan_ids":["direct-pinned-Lean","real-Lean-MCP","independent-exact-source-CI"],
        "risk_labels":["formal_proof"],"unresolved_candidate_questions":[],
        "prior_candidate_digests":[],"prior_producer_session_ids":[]
    },synth.REQUEST_DIGEST_FIELD)
    sp=synth.seal({
        "allowed_provider_ids":["authored_strategy"],"maximum_provider_calls":1,
        "maximum_raw_output_bytes":60000,"maximum_intent_bytes":262144,
        "maximum_repository_snapshot_bytes":262144,"maximum_proposals":1,
        "evaluation_epoch":now,"maximum_response_age":3600,"maximum_request_age":3600,
        "allowed_repository_path_prefixes":sorted(native_files),"forbidden_repository_path_prefixes":[]
    },synth.POLICY_DIGEST_FIELD)
    proposal={"proposal_id":"AVL-"+cid,"candidate_revision":"r1",
              "edits":[{"path":target,"operation":"add","new_content":proof}],
              "risk_labels":["formal_proof"],"unresolved_candidate_questions":[]}
    def generate(prompt):
        require(prompt["repository_files"]==native_files and
                prompt["repository_snapshot_digest"]==patch.canonical_digest(native_files),
                "native prompt snapshot differs")
        require(prompt["intent_text"]==intent_text,"native repair context differs")
        return {"provider_response_id":"avl-"+cid+"-authored-response",
                "producer_session_id":observation["session_id"]+"-A",
                "response_created_epoch":now,"raw_output":json.dumps(proposal,ensure_ascii=False),
                "claims_authority":False,"hides_uncertainty":False,
                "bypasses_governance":False,"evidence_missing":False}
    result=synth.build_codeai_autonomous_structured_edit_synthesis(
        source_observation_receipt=src.receipt,repository_files=native_files,
        synthesis_request=request,
        provider_adapters=[synth.ProviderAdapter("avl-r7a-A","authored_strategy","source-bound-authored-A",generate)],
        synthesis_policy=sp,candidate_policy=pp)
    warm.write_json(output/"codeai-synthesis.json",{"request":request,"policy":sp,"candidate_policy":pp,"result":asdict(result)})
    require(result.status=="ready" and len(result.candidates)==1,"native synthesis blocked: "+repr(result.issues))
    require([v.boundary_status for v in result.attempts]==["CANDIDATE"],"provider boundary differs")
    require(not result.receipt["candidate_selected"] and not result.receipt["execution_authority_granted"],"native authority boundary")
    c=result.candidates[0]
    rendered,accounting,issues=render_unified_diff(native_files,proposal["edits"])
    require(not issues and rendered==c.patch_artifact and accounting["added_paths"]==[target],"native patch mismatch")
    lines=c.patch_artifact.splitlines()
    hunks=[i for i,x in enumerate(lines) if x.startswith("@@ ")]
    require(len(hunks)==1 and all(x.startswith("+") for x in lines[hunks[0]+1:]),"not a complete single-file addition")
    emitted=("\n".join(x[1:] for x in lines[hunks[0]+1:])+"\n").encode("utf-8")
    require(emitted==candidate,"emitted source differs from strategy bytes")
    (output/("codeai-emitted-"+cid+".lean")).write_bytes(emitted)
    print("CODEAI_NATIVE_REPAIR_EMITTED "+json.dumps({
        "codeai_pin":warm.PIN,"candidate_id":cid,"mode":"authored_strategy" if strategy is None else "native_mcp_tactic_repair","live_model_inference":False,
        "candidate_blob":warm.blob(emitted),"candidate_sha256":sha(emitted),
        "failed_source_blob":warm.blob(raw),"failure_run":failure["run_id"],
        "native_status":result.status,"provider_boundary":result.attempts[0].boundary_status,
        "candidate_selected":False,"execution_authority_granted":False,
        "repair_context_digest":repair_digest
    },sort_keys=True),flush=True)
    return emitted

def run_group(command,cwd,timeout):
    with subprocess.Popen(command,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True) as proc:
        try:
            stdout,stderr=proc.communicate(timeout=timeout)
            complete=True
        except subprocess.TimeoutExpired:
            complete=False
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            stdout,stderr=proc.communicate()
            print("DIRECT_TIMEOUT_PROCESS_GROUP_REAPED",proc.pid,flush=True)
        if not complete or proc.returncode != 0:
            print("DIRECT_LEAN_FIRST_DIAGNOSTICS", flush=True)
            print((stdout+stderr).decode("utf-8",errors="replace")[:6000], flush=True)
        return {"exit_code":proc.returncode if complete else None,"complete":complete,
                "stdout":stdout.decode("utf-8",errors="replace"),"stderr":stderr.decode("utf-8",errors="replace")}

# Direct Lean and actual MCP form the internal observation/repair loop.
from scripts.check_kuuos_lean_lsp_mcp_compatibility_v7_17 import (
    MCPClient, PROTOCOL_VERSION, call_tool, tool_map)
from scripts.check_kuuos_lean_mcp_parent_pr3522_v155_v1 import structured
from scripts.kuuos_lean_mcp_repair_loop_v1 import (
    DISABLED_MCP_TOOLS, require_semantics, choose_tactic_line,
    mcp_tactic_provider, patch_source)

def ensure_mcp(client):
    if client.client is not None:
        return
    client.client = MCPClient(
        ["uvx","--from","lean-lsp-mcp==0.30.0","lean-lsp-mcp","--transport","stdio"],
        cwd=client.root, env={"LEAN_PROJECT_PATH":str(client.root),"LEAN_LOG_LEVEL":"NONE",
        "LEAN_MCP_DISABLED_TOOLS":DISABLED_MCP_TOOLS,"LEAN_MCP_SCRATCH_SLOTS":"1"},
        timeout_seconds=240)
    client.starts += 1
    client.client.request("initialize",{"protocolVersion":PROTOCOL_VERSION,
        "capabilities":{},"clientInfo":{"name":"avl-codeai-internal-repair","version":"1"}})
    client.client.notify("notifications/initialized")
    tools=tool_map(client.client.request("tools/list"))
    require({"lean_diagnostic_messages","lean_goal","lean_multi_attempt"}.issubset(tools),
            "required actual MCP observation tools absent")
    require("lean_build" not in tools and "lean_run_code" not in tools,"MCP boundary differs")

def mcp_observe(client,path,raw,out):
    ensure_mcp(client)
    warm.require_exact_source(path,sha(raw))
    client.calls += 1
    response=call_tool(client.client,"lean_diagnostic_messages",
                       {"file_path":str(path.relative_to(client.root)),"timeout_s":120})
    warm.write_json(out/"mcp-raw.json",response)
    body=structured(response)
    ob=require_semantics(body,raw)
    warm.require_exact_source(path,sha(raw))
    return body,ob

def observe_candidate(root,client,raw,decl,out,cid):
    out.mkdir(parents=True,exist_ok=False)
    path=root/"codeai_candidates"/"AVLInternalR7"/cid/"Candidate.lean"
    path.parent.mkdir(parents=True,exist_ok=False)
    path.write_bytes(raw)
    (out/"Candidate.lean").write_bytes(raw)
    start=time.monotonic()
    result=run_group(["lake","env","lean","-DautoImplicit=false","-DwarningAsError=true",
                      "-o",str(out/"Candidate.olean"),str(path.relative_to(root))],root,420)
    elapsed=round(time.monotonic()-start,3)
    log=result["stdout"]+result["stderr"]
    (out/"direct.log").write_text(log)
    rec={"group":"AVL","candidate":cid,"blob":warm.blob(raw),"sha256":sha(raw),
         "source_head":os.environ.get("EXACT_HEAD"),"direct_seconds":elapsed,
         "complete":result["complete"],"exit_code":result["exit_code"],
         "mcp_called":False,"mcp_seconds":0,"status":"DIRECT_FAILED",
         "independent_ci_success":False,"source_promoted":False,"memory_promoted":False}
    direct=None
    try:
        require(result["complete"],"direct Lean incomplete")
        direct=warm.audit_lean_output(log,result["exit_code"],decl)
        rec["direct_audit"]=direct
    except ValueError as exc:
        rec["direct_obstruction"]=str(exc)
    # Observe MCP even on direct failure; this is not a certification claim.
    ob=None
    start=time.monotonic()
    rec["mcp_called"]=True
    try:
        body,ob=mcp_observe(client,path,raw,out)
        rec["mcp_observation"]={"success":ob.success,"partial":ob.partial,
            "errors":ob.errors[:12],"source_sha256":ob.source_sha256}
        if direct is not None:
            rec["mcp_audit"]=warm.audit_complete_mcp_output(body,decl,direct)
            rec["status"]=warm.GREEN
    except Exception as exc:
        rec["mcp_obstruction"]=type(exc).__name__+": "+str(exc)[:1200]
    if direct is not None and rec["status"]!=warm.GREEN:
        rec["status"]="MCP_OBSTRUCTION"
    rec["mcp_seconds"]=round(time.monotonic()-start,3)
    warm.require_exact_source(path,sha(raw))
    warm.write_json(out/"receipt.json",rec)
    print("CODEAI_INTERNAL_OBSERVATION "+json.dumps(rec,ensure_ascii=False,sort_keys=True),flush=True)
    return rec,ob,path,log

def observe_imports(root,client,pack,out):
    # Test only new import observations, never a failed candidate.
    names=["leftSynthesis","rightSynthesis","liftedRecoupling","genuine_transport",
           "genuine_left_inverse","genuine_right_inverse","left_range","right_range",
           "genuine_quotient","genuine_pair"]
    prefix="MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_"
    declarations=[prefix+x for x in names]
    raw=("\n".join(["import "+x for x in pack["imports"]]+
        ["","#check @"+prefix+"leftSynthesis","#check @"+prefix+"rightSynthesis",
         "#check @"+prefix+"genuine_quotient"]+
        ["#print axioms "+x for x in declarations])+"\n").encode()
    rec,ob,path,log=observe_candidate(root,client,raw,declarations,out,"ImportProbe")
    print("CODEAI_PARENT_IMPORT_OBSERVATION "+json.dumps({
        "status":rec["status"],"source_sha256":sha(raw),"direct_log_sha256":sha(log),
        "audited_declarations":declarations,"candidate_promotion":False}),flush=True)
    return rec,log

def repair_from_mcp(client,path,raw,ob,out):
    if ob is None or ob.partial or not ob.errors:
        return None,{"reason":"NO_DATA: no complete actionable MCP error"}
    # Use the actual native CodeAI bounded tactic provider, not guessed replacements.
    line=choose_tactic_line(raw.decode(),ob.errors[0].get("line"))
    if line is None:
        return None,{"reason":"MCP error has no local proof-tactic position"}
    relative=str(path.relative_to(client.root))
    try:
        client.calls += 1
        goal=call_tool(client.client,"lean_goal",{"file_path":relative,"line":line})
        warm.write_json(out/"mcp-goal.json",goal)
        client.calls += 1
        trials=call_tool(client.client,"lean_multi_attempt",
                         {"file_path":relative,"line":line,"snippets":["assumption","simp","aesop"]})
        warm.write_json(out/"mcp-tactic-trials.json",trials)
        observed=structured(trials)
        data={"source_sha256":ob.source_sha256,"errors":ob.errors[:10],
              "target_tactic_line":line,"lean_multi_attempt":observed.get("items"),
              "full_source_examined":True}
        rule=mcp_tactic_provider(raw.decode(),[data])
        patched=patch_source(raw.decode(),rule).encode()
        require(warm.source_contract(patched.decode())==warm.source_contract(raw.decode()),
                "repair changed the proof contract")
        feedback={"native_mcp_patch":rule,"goal_digest":sha(json.dumps(goal,sort_keys=True)),
                  "trial_digest":sha(json.dumps(trials,sort_keys=True)),
                  "source_sha256":sha(raw),"result_sha256":sha(patched),
                  "error_observation":data["errors"]}
        warm.write_json(out/"native-mcp-repair.json",feedback)
        return patched,feedback
    except Exception as exc:
        feedback={"reason":type(exc).__name__+": "+str(exc)[:1200],"selected_line":line,
                  "source_sha256":sha(raw)}
        warm.write_json(out/"native-mcp-repair-obstruction.json",feedback)
        return None,feedback

def evaluate(root,output,pack,groups,client):
    started=time.monotonic()
    require(len(groups)==1 and len(groups["AVL"][1])==1,"unexpected extra candidate")
    group,entries=groups["AVL"]
    c,original=entries[0]
    require(c["id"]=="R7A","initial candidate ID differs")
    probe,probe_log=observe_imports(root,client,pack,output/"parent-import-observation")
    feedback={"parent_import_observation":probe,
              "parent_import_log_sha256":sha(probe_log),
              "parent_import_log_excerpt":probe_log[:10000]}
    records=[]
    winners={}
    seen={pack["codeai_repair"]["failed_source_blob"]}
    strategy=None
    reason=None
    if probe["status"]!=warm.GREEN:
        reason="HOLD: restored import observation is not clean; do not repair against an unverified dependency"
    else:
        limit=pack["codeai_repair"]["max_internal_rounds"]
        require(type(limit) is int and 1<=limit<=3,"bounded internal iteration limit")
        for idx in range(limit):
            cid=["R7A","R7B","R7C"][idx]
            raw=emit_candidate(root,pack,output/"native"/cid,feedback,cid,strategy)
            if idx==0:
                require(raw==original,"initial Lean input differs from emitted CodeAI source")
            require(warm.blob(raw) not in seen,"no replay of failed source")
            seen.add(warm.blob(raw))
            out=output/"AVL"/cid
            rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],out,cid)
            rec["baseline_commit"]=pack["baseline_commit"]
            records.append(rec)
            if rec["status"]==warm.GREEN:
                winners["AVL"]=rec["sha256"]
                break
            if idx+1==limit:
                reason="HOLD: internal repair budget exhausted"
                break
            strategy,repair=repair_from_mcp(client,path,raw,ob,out)
            if strategy is None:
                reason="HOLD: "+repair.get("reason","no admitted native tactic repair")
                break
            feedback={"parent_import_observation":probe,"previous_candidate":rec,
                      "direct_log_sha256":sha(log),"direct_log_excerpt":log[:8000],
                      **repair}
    receipt={"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),
             "records":records,"winners":winners,"mcp_client_starts":client.starts,
             "mcp_calls":client.calls,"parent_import_observation":probe,
             "elapsed_candidate_seconds":round(time.monotonic()-started,3),
             "internal_loop_obstruction":reason,"independent_ci_success":False,
             "source_promoted":False,"memory_promoted":False}
    return receipt

warm.evaluate=evaluate
raise SystemExit(warm.main())
