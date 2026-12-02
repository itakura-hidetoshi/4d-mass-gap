#!/usr/bin/env python3
"""Run pinned KuuOS native structured-edit candidate synthesis before Lean.
Authored strategy is deterministic input, not live provider inference.
Only byte-exact native patch output enters Warm Sandbox. No old candidate rerun.
"""
from dataclasses import asdict
import hashlib
import json
import os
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

def emit_candidate(root, pack, output):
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
    require(failure["artifact_digest"] == "sha256:" + failure["artifact_verified_sha256"],
            "archived artifact digest differs")
    candidate = (root / cfg["candidate_path"]).read_bytes()
    require(warm.blob(candidate) == cfg["candidate_blob"], "strategy blob mismatch")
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
                      "read_only_auxiliary_sources":auxiliary,"all_observed_blob_ids":pack["baseline_blobs"]}
    repair_digest = obs.canonical_digest(repair_context)
    intent_text = ("Repair AVL R5A dependent-type elaboration without altering the original "
                   "AVK synthesis or AVI frame, mathematical obligations, public root, pins or authority. "
                   "Reuse the imported AVK matrix types without independently elaborating duplicated dependent expected types. "
                   "Preserve every R5A audit declaration. Test the emitted source only. "
                   "No prior failed-candidate rerun or live inference.\n"
                   + json.dumps(repair_context, ensure_ascii=False, sort_keys=True, separators=(",",":")))
    intent = obs.seal({
        "intent_id":"PZ37AVL-R6A-local-edge15-repair","source_actor_id":"itakura-hidetoshi",
        "source_channel":"ChatGPT user continuation; request to use KuuOS CodeAI",
        "intent_revision":"r6a-from-observed-r5a",
        "requirements":["Preserve original shared-channel projectors and genuine quotient edge 1--5",
                        "Resolve matrix type elaboration by directly inheriting certified AVK synthesis result types",
                        "Verify only the new candidate"],
        "assumptions":["AVK canonical cache is independently certified",
                       "R5A source and terminal failure are hash-bound",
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
        "session_id":"avl-r6a-"+uuid.uuid4().hex,"nonce_digest":sha(uuid.uuid4().bytes),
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
        "request_id":"AVL-R6A-native-repair","request_revision":"r6a-from-terminal-r5a",
        "intent_text":intent_text,"candidate_count":1,"request_created_epoch":now,
        "requirement_trace_ids":["AVL:actual-AVI-AVK-edge15","AVL:R5A-terminal-type-obstruction",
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
    proposal={"proposal_id":"AVL-R6A","candidate_revision":"r1",
              "edits":[{"path":target,"operation":"add","new_content":proof}],
              "risk_labels":["formal_proof"],"unresolved_candidate_questions":[]}
    def generate(prompt):
        require(prompt["repository_files"]==native_files and
                prompt["repository_snapshot_digest"]==patch.canonical_digest(native_files),
                "native prompt snapshot differs")
        require(prompt["intent_text"]==intent_text,"native repair context differs")
        return {"provider_response_id":"avl-r6a-authored-response",
                "producer_session_id":observation["session_id"]+"-A",
                "response_created_epoch":now,"raw_output":json.dumps(proposal,ensure_ascii=False),
                "claims_authority":False,"hides_uncertainty":False,
                "bypasses_governance":False,"evidence_missing":False}
    result=synth.build_codeai_autonomous_structured_edit_synthesis(
        source_observation_receipt=src.receipt,repository_files=native_files,
        synthesis_request=request,
        provider_adapters=[synth.ProviderAdapter("avl-r6a-A","authored_strategy","source-bound-authored-A",generate)],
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
    (output/"codeai-emitted-R6A.lean").write_bytes(emitted)
    print("CODEAI_NATIVE_REPAIR_EMITTED "+json.dumps({
        "codeai_pin":warm.PIN,"mode":"authored_strategy","live_model_inference":False,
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

original_evaluate=warm.evaluate
def evaluate(root,output,pack,groups,client):
    emitted=emit_candidate(root,pack,output)
    require(len(groups)==1 and len(groups["AVL"][1])==1,"unexpected extra candidate")
    group,entries=groups["AVL"]
    c,raw=entries[0]
    require(raw==emitted and c["id"]=="R6A","Lean input is not the emitted native candidate")
    return original_evaluate(root,output,pack,{"AVL":(group,[(c,emitted)])},client,compile_candidate=run_group)

warm.evaluate=evaluate
raise SystemExit(warm.main())
