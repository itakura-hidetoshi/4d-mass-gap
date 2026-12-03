#!/usr/bin/env python3
"""Construct proof terms inside Lean using source-bound CodeAI rule search.
The authored input is an open target contract, not a complete proof candidate.
MCP goal/hover/trial observations determine the search pool and order.
The original pinned CodeAI synthesis boundary receives only generated terms.
R53 research source is a separate immutable input, not canonical certification.
"""
from dataclasses import asdict
import ast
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
    require(isinstance(strategy,bytes), "no kernel-generated candidate")
    candidate = strategy
    generation=feedback["native_generation"]
    require(generation["status"] in ("KERNEL_GENERATED_ALL_SLOTS","CONDITIONAL_ROUTE_REIFICATION_CANDIDATE") and generation["generated_slots"]==5,"generation not complete")
    if "native_mcp_repair" in feedback:
        q=feedback["native_mcp_repair"]
        require(q["result_sha256"]==sha(candidate) and q.get("patches") and
                all(q["observed_source_sha256"]==p["patch"]["expected_sha256"] for p in q["patches"]),
                "actual MCP repair lineage differs")
    else:
        require(generation["candidate_sha256"]==sha(candidate),"generation binding differs")
    template=(root / cfg["candidate_path"]).read_bytes()
    require(warm.blob(template)==cfg["candidate_blob"], "target template differs")
    require("__CODEAI_SLOT_" not in candidate.decode() and "__CODEAI_DEF_" not in candidate.decode() and
            warm.source_contract(candidate.decode())==warm.source_contract(template.decode()),
            "incomplete proof or changed target contract")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",
                          candidate.decode()),"forbidden generated source")
    require(set(cfg["prior_decl"]) <= set(pack["groups"][0]["declarations"]), "audit declaration lost")
    prior_generator_raw=(root/cfg["generator_failure_path"]).read_bytes()
    require(warm.blob(prior_generator_raw)==cfg["generator_failure_blob"],
            "prior generator failure binding differs")
    prior_generator=json.loads(prior_generator_raw)
    require(prior_generator["candidate_generation_reached"] is False and
            prior_generator["source_head"]=="84beb537d85a0667f8584c64cee82a9d47262a96" and
            prior_generator["canonical_head"]==pack["baseline_commit"],
            "prior generator failure lineage differs")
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
                      "current_internal_lean_mcp_observations":feedback,
                      "prior_generator_obstruction":prior_generator}
    repair_digest = obs.canonical_digest(repair_context)
    intent_text = ("Repair AVL R6A dependent-type elaboration without altering the original "
                   "AVK synthesis or AVI frame, mathematical obligations, public root, pins or authority. "
                   "Use the actual kernel type, residual goals and proof expressions selected by MCP observations. No authored proof slots. "
                   "Preserve every R6A audit declaration. Test the emitted source only. "
                   "No prior failed-candidate rerun or live inference.\n"
                   + json.dumps(repair_context, ensure_ascii=False, sort_keys=True, separators=(",",":")))
    intent = obs.seal({
        "intent_id":"PZ37AVL-R17-native-edge15","source_actor_id":"itakura-hidetoshi",
        "source_channel":"ChatGPT user continuation; request to use KuuOS CodeAI",
        "intent_revision":"r8-native-from-observed-r6a",
        "requirements":["Preserve original shared-channel projectors and genuine quotient edge 1--5",
                        "Resolve matrix type elaboration using certified AVK functions and real internal observations",
                        "Feed direct and MCP failure observations into bounded CodeAI repair; verify only new candidates"],
        "assumptions":["AVK canonical cache is independently certified",
                       "R6A source and terminal failure are hash-bound",
                       "Proof slots generated by Lean kernel rule search with actual MCP observations"],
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
        "session_id":"avl-r8-"+uuid.uuid4().hex,"nonce_digest":sha(uuid.uuid4().bytes),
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
        "allowed_provider_ids":["lean_kernel_observed"],"maximum_provider_calls":1,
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
        if generation["status"]=="CONDITIONAL_ROUTE_REIFICATION_CANDIDATE" and "native_mcp_repair" not in feedback:
            ev=json.loads((root/cfg["r16_terminal_path"]).read_text())
            r15=json.loads((root/cfg["r15_terminal_path"]).read_text())
            historical=Path(feedback["r17_failed_source_path"]).read_bytes()
            mat=(root/cfg["full_evaluation_materialized_path"]).read_bytes()
            recomputed,repairs=r17_reification_candidate(mat,historical,ev["record"],
                r15["inherited_fixed_routes"],ev["residual_routes"],cfg["slots"])
            require(recomputed==candidate and repairs==generation["repairs"],"CodeAI reification provider source binding differs")
            proposal["edits"][0]["new_content"]=recomputed.decode()
        return {"provider_response_id":"avl-"+cid+"-kernel-response",
                "producer_session_id":observation["session_id"]+"-A",
                "response_created_epoch":now,"raw_output":json.dumps(proposal,ensure_ascii=False),
                "claims_authority":False,"hides_uncertainty":False,
                "bypasses_governance":False,"evidence_missing":False}
    result=synth.build_codeai_autonomous_structured_edit_synthesis(
        source_observation_receipt=src.receipt,repository_files=native_files,
        synthesis_request=request,
        provider_adapters=[synth.ProviderAdapter("avl-r17-native-A","lean_kernel_observed","source-bound-kernel-routes",generate)],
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
        "codeai_pin":warm.PIN,"candidate_id":cid,"mode":"lean_kernel_observed","live_model_inference":False,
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
            diagnostic_text=(stdout+stderr).decode("utf-8",errors="replace")
            print("\n".join(x for x in diagnostic_text.splitlines()
                            if re.search(r"\b(?:error|warning)(?:\([^)]*\))?:",x))[:9000],flush=True)
            print(diagnostic_text[:3500],flush=True)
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
    require({"lean_diagnostic_messages","lean_goal","lean_multi_attempt","lean_hover_info"}.issubset(tools),
            "required actual MCP observation tools absent")
    require("lean_build" not in tools and "lean_run_code" not in tools,"MCP boundary differs")

def take_mcp_budget(client):
    if hasattr(client,"codeai_mcp_limit"):
        require(client.calls<client.codeai_mcp_limit,"HOLD_MCP_CALL_BUDGET_EXHAUSTED")
        require(time.monotonic()<client.codeai_deadline,"HOLD_WALL_BUDGET_EXHAUSTED")
    client.calls += 1

def source_evaluation_inventory(raw, declarations, messages, diagnostics, terminal, origin):
    """Complete source observation, not proof certification.
    An early error never discards later declarations or audit observations.
    """
    lines=raw.decode().splitlines()
    starts={}
    for idx,line in enumerate(lines,1):
        m=re.match(r"^(?:def|theorem|abbrev) (p4Q2PZ37AVL_\w+)\b",line)
        if m:
            starts["MGAP4D.MathlibAnalytic."+m.group(1)]=idx
    prints={}
    for idx,line in enumerate(lines,1):
        m=re.fullmatch(r"#print axioms (\S+)\s*",line)
        if m:
            require(m.group(1) not in prints,"duplicate audit command")
            prints[m.group(1)]=idx
    require(set(declarations)<=set(starts) and set(declarations)==set(prints),
            "source declaration/audit inventory differs")
    maps={}
    conflicts=set()
    for message in messages:
        entries=[(name,sorted({x.strip() for x in axioms.split(",") if x.strip()}))
                 for name,axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",message)]
        entries += [(name,[]) for name in re.findall(r"'([^']+)' does not depend on any axioms",message)]
        for name,ax in entries:
            if name in maps and maps[name]!=ax:
                conflicts.add(name)
            maps[name]=ax
    rows=[]
    standard={"Classical.choice","Quot.sound","propext"}
    starts_order=sorted(starts.values())
    first_print=min(prints.values())
    for name in declarations:
        start=starts[name]
        stop=min([x for x in starts_order if x>start]+[first_print])-1
        own=[d for d in diagnostics if type(d.get("line")) is int and
             (start<=d["line"]<=stop or d["line"]==prints[name])]
        if name in conflicts:
            status="CONFLICTING_OBSERVATION"
        elif name in maps:
            if not set(maps[name])<=standard:
                status="AXIOM_OBSTRUCTION"
            elif own:
                status="DIAGNOSTIC_PRESENT"
            else:
                status="AXIOM_OBSERVED_STANDARD_ONLY"
        elif own:
            status="DIAGNOSTIC_PRESENT_NO_AXIOM_PRINT"
        else:
            status="NO_DATA"
        rows.append({"name":name,"declaration_line":start,"end_line":stop,
                     "audit_line":prints[name],"axioms":maps.get(name),
                     "status":status,"diagnostics":own})
    covered=sum(x["status"] not in ("NO_DATA","CONFLICTING_OBSERVATION") for x in rows)
    return {"source_sha256":sha(raw),"origin":origin,"source_lines":len(lines),
            "observed_scope":[1,len(lines)],"terminal":terminal,
            "complete":terminal and covered==len(declarations) and not conflicts,
            "expected_declarations":len(declarations),"accounted_declarations":covered,
            "last_audit_line":max(prints.values()),"rows":rows,
            "all_diagnostics":diagnostics,"proof_authority":False}

def mcp_source_inventory(raw,decl,body):
    require(isinstance(body,dict),"MCP observation malformed")
    items=body.get("items")
    require(isinstance(items,list) and all(isinstance(x,dict) and
            isinstance(x.get("message"),str) and x.get("severity") in
            ("error","warning","info","hint") for x in items),"MCP diagnostic entries malformed")
    terminal=(type(body.get("success")) is bool and body.get("partial") is False
              and body.get("timed_out") is False and "still_elaborating_lines" in body
              and body["still_elaborating_lines"] in (None,[])
              and body.get("failed_dependencies")==[])
    diagnostics=[dict(x,origin="real_lean_mcp") for x in items if x["severity"] in ("error","warning")]
    result=source_evaluation_inventory(raw,decl,[x["message"] for x in items],diagnostics,
                                      terminal,"real_lean_mcp")
    result["still_elaborating_lines"]=body.get("still_elaborating_lines")
    result["partial"]=body.get("partial")
    return result

def mcp_observe(client,path,raw,out,decl):
    ensure_mcp(client)
    limit=client.codeai_same_source_limit
    require(type(limit) is int and 1<=limit<=16,"same-source observation budget invalid")
    for attempt in range(limit):
        warm.require_exact_source(path,sha(raw))
        take_mcp_budget(client)
        response=call_tool(client.client,"lean_diagnostic_messages",
                           {"file_path":str(path.relative_to(client.root)),"timeout_s":120})
        body=structured(response)
        warm.write_json(out/("mcp-observation-"+str(attempt+1)+".json"),response)
        warm.require_exact_source(path,sha(raw))
        coverage=mcp_source_inventory(raw,decl,body)
        warm.write_json(out/"full-source-evaluation.json",coverage)
        print("CODEAI_FULL_SOURCE_OBSERVATION "+json.dumps({
            "source_sha256":sha(raw),"attempt":attempt+1,
            "source_lines":coverage["source_lines"],"terminal":coverage["terminal"],
            "accounted":coverage["accounted_declarations"],"expected":len(decl),
            "complete":coverage["complete"],"still_elaborating_lines":coverage["still_elaborating_lines"],
            "same_source":True},sort_keys=True),flush=True)
        if coverage["terminal"]:
            require(coverage["complete"],"HOLD_FULL_SOURCE_DECLARATION_COVERAGE_INCOMPLETE")
            # All diagnostic rows are preserved, even when the source fails.
            ob=require_semantics(body,raw)
            return body,ob,coverage
        # Do not make a new proof candidate while this one is only partially
        # observed. Re-observe the same unchanged buffer in the same MCP session.
        if body.get("partial") is not True:
            raise ValueError("HOLD_FULL_SOURCE_TERMINAL_STATE_UNAVAILABLE")
    raise ValueError("HOLD_FULL_SOURCE_OBSERVATION_BUDGET_EXHAUSTED")

def ordered_internal_gates(mcp_phase,direct_phase):
    """CodeAI's internal gate: no direct Lean call before complete MCP success."""
    accepted=mcp_phase()
    if not accepted:
        return "MCP_OBSTRUCTION"
    return direct_phase()

def direct_diagnostics(log,relative):
    rows=[]
    pattern=re.compile(r"(?m)^"+re.escape(relative)+r":(\d+):(\d+): (error|warning)(?:\([^)]*\))?: ([^\n]*)")
    for m in pattern.finditer(log):
        d={"line":int(m[1]),"column":int(m[2])+1,"severity":m[3],
           "message":m[4],"origin":"direct_lean"}
        if d not in rows:
            rows.append(d)
    return rows

def observe_candidate(root,client,raw,decl,out,cid):
    out.mkdir(parents=True,exist_ok=False)
    path=root/"codeai_candidates"/"AVLNativeR17"/cid/"Candidate.lean"
    path.parent.mkdir(parents=True,exist_ok=False)
    path.write_bytes(raw)
    (out/"Candidate.lean").write_bytes(raw)
    rec={"group":"AVL","candidate":cid,"blob":warm.blob(raw),"sha256":sha(raw),
         "source_head":os.environ.get("EXACT_HEAD"),"gate_order":[],
         "direct_called":False,"direct_seconds":0,"complete":None,"exit_code":None,
         "mcp_called":False,"mcp_seconds":0,"status":"MCP_OBSTRUCTION",
         "independent_ci_success":False,"source_promoted":False,"memory_promoted":False}
    ob=None
    log=""
    def mcp_phase():
        nonlocal ob
        warm.require_exact_source(path,sha(raw))
        rec["mcp_called"]=True
        rec["gate_order"].append("real_lean_mcp")
        t=time.monotonic()
        try:
            body,ob,coverage=mcp_observe(client,path,raw,out,decl)
            rec["full_source_evaluation"]=coverage
            rec["mcp_observation"]={"success":ob.success,"partial":ob.partial,
                "errors":ob.errors,"source_sha256":ob.source_sha256}
            rec["mcp_diagnostics"]=[dict(d,origin="real_lean_mcp") for d in ob.diagnostics
                                    if d.get("severity") in ("error","warning")]
            require(ob.success and not ob.partial and not ob.errors,
                    "MCP semantic obstruction")
            mcp_log="\n".join(item["message"] for item in body["items"])
            observed=warm.audit_lean_output(mcp_log,0,decl)
            rec["mcp_audit"]=warm.audit_complete_mcp_output(body,decl,observed)
            rec["mcp_gate"]="SUCCESS"
            return True
        except Exception as exc:
            rec["mcp_gate"]="HOLD"
            rec["failure_stage"]="real_lean_mcp"
            rec["mcp_obstruction"]=type(exc).__name__+": "+str(exc)[:1500]
            return False
        finally:
            if (out/"full-source-evaluation.json").exists():
                rec["full_source_evaluation"]=json.loads((out/"full-source-evaluation.json").read_text())
            rec["mcp_seconds"]=round(time.monotonic()-t,3)
            warm.require_exact_source(path,sha(raw))
            print("CODEAI_INTERNAL_MCP_GATE "+json.dumps({
                "candidate":cid,"sha256":sha(raw),"gate":rec.get("mcp_gate"),
                "seconds":rec["mcp_seconds"],"direct_called":False},sort_keys=True),flush=True)

    def direct_phase():
        nonlocal log
        require(rec.get("mcp_gate")=="SUCCESS","direct phase before MCP success")
        warm.require_exact_source(path,sha(raw))
        rec["gate_order"].append("direct_lean")
        rec["direct_called"]=True
        t=time.monotonic()
        result=run_group(["lake","env","lean","-DautoImplicit=false","-DwarningAsError=true",
                          "-o",str(out/"Candidate.olean"),str(path.relative_to(root))],root,420)
        rec.update({"direct_seconds":round(time.monotonic()-t,3),
                    "complete":result["complete"],"exit_code":result["exit_code"]})
        log=result["stdout"]+result["stderr"]
        (out/"direct.log").write_text(log)
        rec["direct_log_sha256"]=sha(log)
        rec["direct_diagnostics"]=direct_diagnostics(log,str(path.relative_to(root)))
        rec["direct_full_source_evaluation"]=source_evaluation_inventory(raw,decl,[log],
            rec["direct_diagnostics"],result["complete"] is True and type(result["exit_code"]) is int,"direct_lean")
        warm.write_json(out/"direct-full-source-evaluation.json",rec["direct_full_source_evaluation"])
        try:
            require(result["complete"] and rec["direct_full_source_evaluation"]["complete"],"direct Lean full-source evaluation incomplete")
            direct=warm.audit_lean_output(log,result["exit_code"],decl)
            rec["direct_audit"]=direct
            require(direct==rec["mcp_audit"] and rec["full_source_evaluation"]["complete"],"direct/MCP audit or coverage differs")
            warm.require_exact_source(path,sha(raw))
            rec["direct_gate"]="SUCCESS"
            return warm.GREEN
        except ValueError as exc:
            rec["direct_gate"]="HOLD"
            rec["failure_stage"]="direct_lean"
            rec["direct_obstruction"]=str(exc)
            return "DIRECT_FAILED"

    rec["status"]=ordered_internal_gates(mcp_phase,direct_phase)
    warm.require_exact_source(path,sha(raw))
    require(rec["status"]!=warm.GREEN or rec["gate_order"]==["real_lean_mcp","direct_lean"],
            "gate order differs")
    warm.write_json(out/"receipt.json",rec)
    print("CODEAI_INTERNAL_OBSERVATION "+json.dumps(rec,ensure_ascii=False,sort_keys=True),flush=True)
    return rec,ob,path,log

def lean_name(n):
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+",n) is not None,
            "invalid native rule name")
    v="Name.anonymous"
    for p in n.split("."):
        v="(Name.str "+v+" "+json.dumps(p)+")"
    return v

def query(client,tool,args,out):
    ensure_mcp(client)
    take_mcp_budget(client)
    response=call_tool(client.client,tool,args)
    warm.write_json(out,response)
    return structured(response)

def observe_parent(root,client,pack,out):
    names=pack["codeai_repair"]["parent_names"]
    lines=["import "+x for x in pack["imports"]]+["","open Lean"]
    positions={}
    for n in names:
        positions[n]=len(lines)+1
        lines.append("#check @"+n)
    for n in names:
        lines += ["#print axioms "+n,
                  "run_cmd do",
                  "  let n := "+lean_name(n),
                  "  let env ← getEnv",
                  '  let some info := env.find? n | throwError "missing source constant"',
                  "  let ty := reprStr info.type",
                  "  let v := info.value? (allowOpaque := true)",
                  "  let refs := (v.map (fun e => e.getUsedConstants.map Name.toString)).getD #[]",
                  "  let ax ← Lean.collectAxioms n",
                  '  let payload := Lean.Json.mkObj [("name",Lean.toJson n.toString),',
                  '    ("type_expr",Lean.toJson ty),("is_theorem",Lean.toJson info.isTheorem),',
                  '    ("has_value",Lean.toJson v.isSome),',
                  '    ("type_constants",Lean.toJson (info.type.getUsedConstants.map Name.toString)),',
                  '    ("proof_constants",Lean.toJson refs),',
                  '    ("axioms",Lean.toJson (ax.map Name.toString))]',
                  '  Lean.Elab.Command.liftIO <| IO.println ("CODEAI_PARENT_TYPE " ++ payload.compress)']
    raw=("\n".join(lines)+"\n").encode()
    rec,ob,path,log=observe_candidate(root,client,raw,names,out,"ParentTypeProbe")
    require(rec["status"]==warm.GREEN,"parent kernel/MCP obstruction: "+str(rec.get("direct_obstruction",rec.get("mcp_obstruction","unknown"))))
    rows=[json.loads(line.split("CODEAI_PARENT_TYPE ",1)[1]) for line in log.splitlines()
          if line.startswith("CODEAI_PARENT_TYPE ")]
    require(len(rows)==len(names) and {x["name"] for x in rows}==set(names),"parent type rows incomplete")
    observed=[]
    parent_rules=[]
    for i,row in enumerate(rows):
        n=row["name"]
        require(row["has_value"] and row["type_expr"] and
                set(row["axioms"])<= {"propext","Classical.choice","Quot.sound"},
                "parent value/axiom obstruction")
        if not row["is_theorem"]:
            continue
        hover=query(client,"lean_hover_info",
                    {"file_path":str(path.relative_to(root)),"line":positions[n],
                     "column":len("#check @")+len(n)-len(n.rsplit(".",1)[-1])+1},
                    out/("hover-"+str(i)+".json"))
        info=hover.get("info")
        diagnostics=hover.get("diagnostics")
        if isinstance(info,str) and n.rsplit(".",1)[-1] in info and isinstance(diagnostics,list) and not any(
                d.get("severity") in ("error","warning") for d in diagnostics if isinstance(d,dict)):
            parent_rules.append(n)
            observed.append({"rule":n,"hover_sha256":sha(json.dumps(hover,sort_keys=True)),
                             "type_sha256":sha(row["type_expr"])})
    require(parent_rules,"no MCP-observed parent rules")
    warm.write_json(out/"parent-kernel-types.json",rows)
    result={"status":"PARENT_RULES_OBSERVED","rule_pool":parent_rules,"observations":observed,
            "direct_log_sha256":sha(log),"parent_type_digest":sha(json.dumps(rows,sort_keys=True)),
            "source_sha256":sha(raw)}
    warm.write_json(out/"selection-input.json",result)
    print("CODEAI_PARENT_RULE_POOL "+json.dumps(result,sort_keys=True),flush=True)
    return result

def recall_parent_observation(root,pack,out):
    """Reuse only the exact successful parent observation already captured in R3.
    The actual restored .olean environment remains subject to native Lean type
    checks in subsequent construction; this receipt grants no proof authority.
    """
    cfg=pack["codeai_repair"]
    warm.snapshot(root,pack)
    raw=(root/cfg["coordinate_obstruction_path"]).read_bytes()
    require(warm.blob(raw)==cfg["coordinate_obstruction_blob"],"R3 evidence blob differs")
    ev=json.loads(raw)
    require(ev["source_head"]=="ef85a387b068fc4879271c9341e5a914cf10f561" and
            ev["run_id"]==46995861804 and ev["job_id"]==143875064477 and
            ev["artifact_id"]==15666563205 and
            ev["canonical_head"]==pack["baseline_commit"] and
            ev["canonical_tree"]==cfg["baseline_tree"] and
            ev["codeai_pin"]==pack["codeai_pin"] and ev["baseline_blobs"]==pack["baseline_blobs"] and
            ev["imports"]==pack["imports"],"parent observation scope changed")
    parent=ev["parent_observation"]
    probe=ev["parent_probe"]
    require(parent["status"]=="PARENT_RULES_OBSERVED" and
            parent["source_sha256"]==probe["sha256"] and
            probe["source_head"]==ev["source_head"] and probe["status"]==warm.GREEN and
            probe["complete"] is True and probe["exit_code"]==0 and
            probe["mcp_observation"]["success"] is True and
            probe["mcp_observation"]["partial"] is False and not probe["mcp_observation"]["errors"],
            "parent observation incomplete")
    da=probe["direct_audit"]; ma=probe["mcp_audit"]
    require(da["axioms"]==ma["axioms"] and set(da["axioms"])==set(cfg["parent_names"]) and
            all(not a["error_count"] and not a["warning_count"] and not a["sorryAx"] for a in (da,ma)),
            "parent axiom inventory differs")
    require(len(parent["rule_pool"])==len(parent["observations"])==6 and
            set(parent["rule_pool"])=={x["rule"] for x in parent["observations"]} and
            set(parent["rule_pool"])<=set(da["axioms"]), "parent rule inventory differs")
    require(all(re.fullmatch(r"[0-9a-f]{64}",x[k]) for x in parent["observations"]
                for k in ("hover_sha256","type_sha256")),"parent observation digest absent")
    failed=ev["coordinate_obstruction"]
    require(failed["status"]=="DIRECT_FAILED" and failed["complete"] is True and
            failed["source_head"]==ev["source_head"] and failed["mcp_observation"]["partial"] is False and
            any(e["line"]==79 and e["message"]=="invalid atom" for e in failed["mcp_observation"]["errors"]),
            "coordinate repair lacks actual diagnostic")
    # Bind the exact small edit to its immutable original helper, not a guessed proof.
    old=(root/Path(cfg["candidate_path"]).parent/"inputs/R8-R3-coordinate_kernel.lean.txt").read_bytes()
    new=(root/Path(cfg["candidate_path"]).parent/"coordinate_kernel.lean.txt").read_bytes()
    require(warm.blob(old)==ev["helper_old_blob"] and warm.blob(new)==cfg["coordinate_kernel_blob"],
            "coordinate syntax source mismatch")
    rule=ev["repair"]
    require(old.decode().count(rule["old"])==1 and
            old.decode().replace(rule["old"],rule["new"]).encode()==new,
            "repair changed more than observed syntax atom")
    out.mkdir(parents=True,exist_ok=False)
    warm.write_json(out/"reused-parent-observation.json",ev)
    result={**parent,"reused_from_run":ev["run_id"],"reused_declarations":len(da["axioms"]),
            "reused_hover_observations":len(parent["observations"]),
            "new_parent_probe_calls":0,"evidence_blob":cfg["coordinate_obstruction_blob"],
            "scope":"exact historical input to new native applications",
            "proof_authority":False}
    warm.write_json(out/"selection-input.json",result)
    print("CODEAI_PARENT_OBSERVATION_REUSED "+json.dumps(result,sort_keys=True),flush=True)
    return result

def insert_helper(source,helper):
    lines=source.splitlines(keepends=True)
    k=0
    while k<len(lines) and lines[k].startswith("import "):
        k+=1
    require(k>0,"target imports absent")
    return "".join(lines[:k])+"\nset_option Elab.async false\n"+helper+"\n"+"".join(lines[k:])

def json_rows(log,marker):
    rows=[]
    for match in re.finditer(re.escape(marker)+r"\s+(?=\{)",log):
        try:
            row,_=json.JSONDecoder().raw_decode(log[match.end():])
            rows.append(row)
        except ValueError:
            pass
    return rows

def generate_coordinates(root,client,template,pack,group,parent,out,override=None,cid="CoordinateConstructor",render_only=False):
    cfg=pack["codeai_repair"]
    require(parent["status"]=="PARENT_RULES_OBSERVED" and parent["parent_type_digest"],
            "coordinate generation needs actual parent type observations")
    source=template.decode()
    boundary="theorem p4Q2PZ37AVL_left_fixed "
    require(source.count(boundary)==1,"coordinate prefix boundary differs")
    prefix=source.split(boundary,1)[0]
    path=root/Path(cfg["candidate_path"]).parent/"coordinate_kernel.lean.txt"
    helper=path.read_bytes()
    require(warm.blob(helper)==cfg["coordinate_kernel_blob"],
            "coordinate constructor blob differs")
    if override is not None:
        helper=override
    actual_slots={"leftCoordinate":("WL","U1"),"rightCoordinate":("WR","U5")}
    require(set(actual_slots)==set(cfg["definition_slots"]),"coordinate slot inventory differs")
    for label,(local_matrix,global_matrix) in actual_slots.items():
        m="__CODEAI_DEF_"+label+"__"
        require(prefix.count(m)==1,"coordinate target slot differs")
        prefix=prefix.replace(m,'avl_codeai_coordinate "'+label+'" ('+local_matrix+') ('+global_matrix+')')
    # Open proof slots are never compiled in this stage. Only actual coordinate
    # definitions and their prerequisites are materialized.
    proof_names={ "MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_"+x for x in cfg["slots"] }
    declared=[n for n in group["declarations"] if n not in proof_names]
    scratch=insert_helper(prefix,helper.decode())+"\nend Genuine\nend\nend MGAP4D.MathlibAnalytic\n"
    scratch+="\n".join("#print axioms "+n for n in declared)+"\n"
    raw=scratch.encode()
    if render_only:
        return raw
    rec,ob,lean_path,log=observe_candidate(root,client,raw,declared,out,cid)
    rows=json_rows(log,"CODEAI_COORDINATE_TERM")
    warm.write_json(out/"coordinate-terms.json",rows)
    if rec["status"]!=warm.GREEN:
        raise StageFailure("coordinate",rec,raw,lean_path,log,helper,out)
    require(len(rows)==len(actual_slots) and {v.get("slot") for v in rows}==set(actual_slots),
            "actual generated coordinate term inventory incomplete")
    for row in rows:
        require(row.get("status")=="KERNEL_COORDINATE_GENERATED" and row.get("type_expr") and
                row.get("value_expr") and row.get("bindings") and
                isinstance(row.get("source_term"),str) and row["source_term"].strip(),
                "unresolved coordinate expression")
        slot="__CODEAI_DEF_"+row["slot"]+"__"
        require(source.count(slot)==1,"coordinate materialization target differs")
        source=source.replace(slot,row["source_term"].replace("\n","\n    "))
    require("__CODEAI_DEF_" not in source and
            warm.source_contract(source)==warm.source_contract(template.decode()),
            "coordinate generation changed mathematical theorem contract")
    generated=source.encode()
    (out/"CoordinateMaterializedTemplate.lean.txt").write_bytes(generated)
    receipt={"status":"KERNEL_COORDINATES_GENERATED","count":len(rows),
             "parent_type_digest":parent["parent_type_digest"],
             "input_template_sha256":sha(template),"output_template_sha256":sha(generated),
             "coordinate_expression_digest":sha(json.dumps(rows,sort_keys=True)),
             "scratch_sha256":sha(raw),"observation":rec,
             "source_promoted":False}
    warm.write_json(out/"coordinate-generation.json",receipt)
    print("CODEAI_KERNEL_COORDINATES_GENERATED "+json.dumps({
        k:v for k,v in receipt.items() if k!="observation"},sort_keys=True),flush=True)
    return generated,receipt

def goal_probe_source(template,cfg):
    text=template.decode()
    marker="__CODEAI_SLOT_"+cfg["slots"][0]+"__"
    require(text.count(marker)==1,"first target slot ambiguous")
    return (text.split(marker,1)[0]+"skip\nend Genuine\nend\nend MGAP4D.MathlibAnalytic\n").encode()

def goal_context_before(body):
    if not isinstance(body,dict) or body.get("line_context")!="  skip":
        return []
    goals=body.get("goals_before")
    if goals is None:
        goals=body.get("goals")
    if isinstance(goals,list) and all(isinstance(x,str) and "⊢" in x for x in goals):
        return goals
    return []

def recall_coordinate_checkpoint(root,pack,group,template,parent,out):
    cfg=pack["codeai_repair"]
    warm.snapshot(root,pack)
    raw=(root/cfg["coordinate_checkpoint_path"]).read_bytes()
    require(warm.blob(raw)==cfg["coordinate_checkpoint_blob"],"R12 checkpoint evidence blob differs")
    ev=json.loads(raw)
    require(ev["source_head"]=="92411d4aeafcea5e3cd22b4f07bfefbde08aa32d" and
            ev["run_id"]==47021045416 and ev["job_id"]==143962618807 and
            ev["artifact_id"]==15680580306 and ev["artifact_bytes_reobserved"] is True and
            ev["artifact_digest"]=="sha256:5062fede33d59d0a673fc46a6b13b983e7f1b81ada29160437fa34f0e2567b44" and
            ev["baseline_commit"]==pack["baseline_commit"] and ev["baseline_tree"]==cfg["baseline_tree"],
            "R12 coordinate checkpoint lineage differs")
    gen=ev["coordinate_generation"]; rec=gen["observation"]
    proof_names={"MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_"+x for x in cfg["slots"]}
    decl=[n for n in group["declarations"] if n not in proof_names]
    require(gen["status"]=="KERNEL_COORDINATES_GENERATED" and gen["count"]==2 and
            gen["input_template_sha256"]==sha(template) and
            gen["parent_type_digest"]==parent["parent_type_digest"] and
            gen["scratch_sha256"]==rec["sha256"] and rec["source_head"]==ev["source_head"] and
            rec["status"]==warm.GREEN and rec["gate_order"]==["real_lean_mcp","direct_lean"] and
            rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS" and rec["complete"] is True and
            rec["exit_code"]==0 and rec["direct_audit"]==rec["mcp_audit"] and
            rec["direct_audit"]["audited_declarations"]==decl and len(decl)==38 and
            not rec["direct_audit"]["error_count"] and not rec["direct_audit"]["warning_count"] and
            rec["direct_audit"]["sorryAx"] is False,"R12 candidate-only checkpoint gates differ")
    materialized=(root/cfg["materialized_checkpoint_path"]).read_bytes()
    require(warm.blob(materialized)==cfg["materialized_checkpoint_blob"]==ev["materialized_template_blob"] and
            sha(materialized)==gen["output_template_sha256"] and
            warm.source_contract(materialized.decode())==warm.source_contract(template.decode()) and
            "__CODEAI_DEF_" not in materialized.decode() and
            all(materialized.decode().count("__CODEAI_SLOT_"+x+"__")==1 for x in cfg["slots"]),
            "R12 materialized coordinate source differs")
    goal=ev["goal_observation"]
    old_probe=goal_probe_source(materialized,cfg)
    require(sha(old_probe)==goal["reconstructed_input_sha256"] and
            goal_context_before(goal) and any("t : Fin (sorry + sorry + sorry + 1)" in x
                     for x in goal_context_before(goal)),"R12 observed goal context differs")
    out.mkdir(parents=True,exist_ok=False)
    warm.write_json(out/"reused-coordinate-checkpoint.json",ev)
    (out/"CoordinateMaterializedTemplate.lean.txt").write_bytes(materialized)
    print("CODEAI_COORDINATE_CHECKPOINT_REUSED "+json.dumps({
        "source_run":ev["run_id"],"generated_coordinates":gen["count"],
        "historical_audits":len(decl),"new_coordinate_generation_calls":0,
        "materialized_sha256":sha(materialized),"scope":"historical candidate only",
        "final_source_revalidation_required":True}),flush=True)
    # This is a historical goal observation, not a fabricated Lean diagnostic.
    failure_record={"sha256":sha(old_probe),"failure_stage":"goal_context",
                    "goal_observation":goal,"source_head":ev["source_head"],
                    "status":"GOAL_CONTEXT_OBSTRUCTION","proof_authority":False}
    return materialized,gen,failure_record,old_probe

def goal_order(root,client,template,cfg,out,initial,cid="GoalProbe"):
    out.mkdir(parents=True,exist_ok=False)
    prefix=goal_probe_source(template,cfg).decode()
    path=root/"codeai_candidates"/"AVLNativeR17"/cid/"Goal.lean"
    path.parent.mkdir(parents=True,exist_ok=False)
    path.write_text(prefix)
    line=prefix.splitlines().index("  skip")+1
    rel=str(path.relative_to(root))
    g=query(client,"lean_goal",{"file_path":rel,"line":line},out/"goal.json")
    warm.require_exact_source(path,sha(prefix))
    actual_goals=goal_context_before(g)
    if not actual_goals or any(re.search(r"\bsorry(?:Ax)?\b",x) for x in actual_goals):
        rec={"sha256":sha(prefix),"failure_stage":"goal_context","goal_observation":g,
             "query_line":line,"source_head":os.environ.get("EXACT_HEAD"),
             "status":"GOAL_CONTEXT_OBSTRUCTION","proof_authority":False}
        warm.write_json(out/"goal-obstruction.json",rec)
        raise StageFailure("goal_context",rec,prefix.encode(),path,"",template,out)
    shortlist=[n for n in cfg["local_rules"] if n.endswith(("quot_fixed_of_support","quot_fixed_of_range","supported_fixed"))]
    require(shortlist,"no bounded rules for first goal")
    snippets=["apply "+n for n in shortlist]
    trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,"snippets":snippets},
                 out/"trials.json")
    items=trials.get("items")
    require(isinstance(items,list) and len(items)==len(snippets),"MCP trial observations incomplete")
    scored=[]
    for n,snippet,item in zip(shortlist,snippets,items):
        if not isinstance(item,dict) or item.get("snippet")!=snippet or item.get("timed_out") is not False:
            continue
        ds=item.get("diagnostics")
        goals=item.get("goals")
        if not isinstance(ds,list) or not isinstance(goals,list):
            continue
        errors=[d for d in ds if isinstance(d,dict) and d.get("severity")=="error"]
        residual_only=bool(goals) and all("unsolved goals" in str(d.get("message","")).lower() for d in errors)
        if not errors or residual_only:
            scored.append((len(goals),n))
    warm.require_exact_source(path,sha(prefix))
    # An observed residual is not a refutation; an empty preference leaves all allowed rules for native search.
    preferred=[n for _,n in sorted(scored)]
    rules=list(dict.fromkeys(preferred+cfg["local_rules"]+initial["rule_pool"]))
    data={"status":"MCP_GOAL_ROUTE_OBSERVED","goal_sha256":sha(json.dumps(g,sort_keys=True)),
          "trial_sha256":sha(json.dumps(trials,sort_keys=True)),"ranked_first_goal_rules":preferred,
          "rule_pool":rules,"goal_excerpt":"\n".join(actual_goals)[:4000],"goal_field":"goals_before" if g.get("goals_before") else "goals",
          "residual_counts":[[n,k] for k,n in sorted(scored)],"direct_route_found":bool(scored)}
    warm.write_json(out/"rule-order.json",data)
    print("CODEAI_MCP_PRE_GENERATION "+json.dumps(data,ensure_ascii=False),flush=True)
    return data

def render_search_source(root,template,pack,rule_pool,override=None):
    cfg=pack["codeai_repair"]
    original=(root/cfg["original_rule_source"]).read_bytes()
    require(warm.blob(original)==cfg["original_rule_blob"],"original R53 research source differs")
    helpers=[ast.literal_eval(n.value) for n in ast.parse(original).body if isinstance(n,ast.Assign)
             and any(isinstance(x,ast.Name) and x.id=="HELPER" for x in n.targets)]
    require(len(helpers)==1 and "safeTrial" in helpers[0],"original Lean search helper unavailable")
    adapter=(root/Path(cfg["candidate_path"]).parent/"local_rule_search.lean.txt").read_bytes()
    require(warm.blob(adapter)=="585c1358afcf9e7b100f3fbec3ce46c4ace441d7","local search adapter differs")
    if override is not None:
        adapter=override
    rules=rule_pool
    adapter=adapter.decode().replace("__CODEAI_NATIVE_RULE_POOL__","#["+",".join(map(lean_name,rules))+"]")
    require("__CODEAI_NATIVE_RULE_POOL__" not in adapter,"uninstantiated native rule pool")
    lines=template.decode().splitlines(keepends=True)
    k=0
    while k<len(lines) and lines[k].startswith("import "):
        k+=1
    require(k>0,"target imports absent")
    scratch="".join(lines[:k])+"\n"+helpers[0]+"\n"+adapter+"\n"+"".join(lines[k:])
    for slot in cfg["slots"]:
        m="__CODEAI_SLOT_"+slot+"__"
        require(scratch.count(m)==1,"target slot differs: "+slot)
        scratch=scratch.replace(m,'avl_codeai_route "'+slot+'"')
    raw=scratch.encode()
    return raw

def kernel_generate(root,client,template,pack,group,feedback,out,cid,override=None):
    cfg=pack["codeai_repair"]
    out.mkdir(parents=True,exist_ok=False)
    helper_source=override if override is not None else (root/Path(cfg["candidate_path"]).parent/"local_rule_search.lean.txt").read_bytes()
    rules=feedback["mcp_goal_selection"]["rule_pool"]
    raw=render_search_source(root,template,pack,rules,override)
    raw=r16_fixed_materialization(raw,feedback["inherited_fixed_routes"])
    raw=r16_local_budget(raw,helper_source)
    search_source_sha256=sha(raw)
    rec,ob,path,log=observe_candidate(root,client,raw,group["declarations"],out/"observation",cid+"Search")
    routes=json_rows(log,"CODEAI_NATIVE_ROUTE")
    routes.extend(dict(r,origin="reused_R15_actual_MCP_revalidate_new_source") for r in feedback["inherited_fixed_routes"])
    warm.write_json(out/"routes.json",routes)
    if rec["status"]!=warm.GREEN:
        raise StageFailure("search",rec,raw,path,log,helper_source,out)
    require(len(routes)==len(cfg["slots"]) and {x.get("slot") for x in routes}==set(cfg["slots"]),
            "native route inventory incomplete")
    candidate=template.decode()
    for row in routes:
        require(row.get("status")=="KERNEL_TERM_GENERATED" and row.get("proof_expr_hash") and row.get("goal_hash") and
                isinstance(row.get("source_term"),str) and row["source_term"].strip(),"unresolved native route")
        row["source_term_sha256"]=sha(row["source_term"])
        candidate=candidate.replace("__CODEAI_SLOT_"+row["slot"]+"__","exact "+row["source_term"].replace("\n","\n    "))
    raw=r16_local_budget(candidate.encode(),helper_source)
    candidate=raw.decode()
    require("__CODEAI_SLOT_" not in candidate and warm.source_contract(candidate)==warm.source_contract(template.decode("utf-8")),
            "generated term violates target contract")
    (out/"Generated.lean").write_bytes(raw)
    receipt={"status":"KERNEL_GENERATED_ALL_SLOTS","generated_slots":len(routes),
             "candidate_sha256":sha(raw),"candidate_blob":warm.blob(raw),"routes_digest":sha(json.dumps(routes,sort_keys=True)),
             "rule_pool":rules,"search_source_sha256":search_source_sha256,"search_log_sha256":sha(log),
             "r53_reference":cfg["original_rule_ref"],"r53_blob":cfg["original_rule_blob"],
             "coordinate_generation_digest":sha(json.dumps(feedback["coordinate_generation"],sort_keys=True)),
             "source_promoted":False}
    warm.write_json(out/"generation.json",receipt)
    print("CODEAI_KERNEL_GENERATED "+json.dumps(receipt,sort_keys=True),flush=True)
    return raw,receipt


class StageFailure(Exception):
    def __init__(self, stage, record, raw, path, log, helper, output):
        super().__init__(stage+" observation failed")
        self.stage=stage
        self.record=record
        self.raw=raw
        self.path=path
        self.log=log
        self.helper=helper
        self.output=output

def complete_errors(rec,raw):
    """Select the actual failing phase. MCP success never erases direct errors."""
    require(rec["sha256"]==sha(raw),"diagnostic source hash mismatch")
    if rec.get("failure_stage")=="goal_context":
        g=rec.get("goal_observation")
        goals=goal_context_before(g)
        require(goals,"NO_DATA: complete goal context unavailable")
        # The actual goal text is a context observation, not a compiler error.
        return [{"origin":"real_lean_mcp_goal","severity":"context",
                 "line":g.get("line",rec.get("query_line")),"message":x} for x in goals]
    o=rec.get("mcp_observation")
    bound=isinstance(o,dict) and o.get("source_sha256")==sha(raw) and o.get("partial") is False
    if rec.get("failure_stage")=="direct_lean":
        require(bound and o.get("success") is True and not o.get("errors"),
                "NO_DATA: direct failure lacks preceding complete MCP observation")
        require(rec.get("complete") is True,"NO_DATA: incomplete direct observation")
        rows=rec.get("direct_diagnostics")
        require(isinstance(rows,list) and rows and all(d.get("origin")=="direct_lean"
                 for d in rows),"NO_DATA: actual direct diagnostics unavailable")
        return rows
    if bound and o.get("success") is False and isinstance(o.get("errors"),list) and o["errors"]:
        return [dict(d,origin="real_lean_mcp") for d in o["errors"]]
    rows=rec.get("mcp_diagnostics")
    if bound and rec.get("failure_stage")=="real_lean_mcp" and isinstance(rows,list) and rows:
        return rows
    raise ValueError("NO_DATA: complete actionable diagnostics unavailable")


def r15_batch_search_edit(failure):
    """Select a search policy for every observed failing proof slot at once.
    These are typed-rule preferences, not preconstructed proof terms."""
    require_full_failure_observation(failure.record)
    errors=complete_errors(failure.record,failure.raw)
    cov=failure.record["full_source_evaluation"]
    if failure.record.get("failure_stage")=="direct_lean":
        cov=failure.record["direct_full_source_evaluation"]
    slots=("left_fixed","right_fixed","left_coordinate_injective",
           "right_coordinate_injective","genuine_edge15")
    full=lambda slot: "MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_"+slot
    labels=set()
    for d in errors:
        line=d.get("line")
        matches=[s for s in slots for row in cov["rows"]
                 if row["name"]==full(s) and type(line) is int and
                 (row["declaration_line"]<=line<=row["end_line"] or line==row["audit_line"])]
        require(len(matches)==1 and d.get("severity")=="error" and
                ("timeout at "+chr(96)+"whnf"+chr(96) in d.get("message","") or
                 "CodeAI: no complete route for "+matches[0] in d.get("message","")),
                "HOLD_UNADMITTED_BATCH_SEARCH_DIAGNOSTIC")
        labels.add(matches[0])
    require(labels,"no observed failed route slots")
    old=failure.helper.decode()
    if "def repairTier (label : String)" not in old:
        require(labels==set(slots[1:]),"first R15 batch does not match R14 observed four slots")
        new=old
        def edit(a,b):
            nonlocal new
            require(new.count(a)==1,"R15 helper anchor differs: "+a[:80])
            new=new.replace(a,b,1)
        edit("  events : IO.Ref (Array Json)\n",
             "  events : IO.Ref (Array Json)\n  focused : Bool\n")
        edit("  initial.restore\n  if KuuOSR53Search.closedExpr target then",
             """  initial.restore
  -- For a syntactically visible forall, introduce before expensive wrong-rule trials.
  if tr.focused && target.isForall then
    let state ← Meta.saveState
    let introduced ← try
      let (_, child) ← goal.intro1P
      solve child rules facts (fuel-1) (ancestors.push target) tr
    catch _ => pure false
    if introduced then
      event tr target "local_intro_early" "MATCH"
      return true
    state.restore
  let searchRules := if tr.focused && !ancestors.isEmpty && !rules.isEmpty then
    (rules.extract 1 rules.size).push rules[0]!
    else rules
  if KuuOSR53Search.closedExpr target then""")
        require(new.count("for rule in rules do")==2,"R15 solver loop inventory differs")
        new=new.replace("for rule in rules do","for rule in searchRules do")
        tier_lines=["def repairTier (label : String) : Nat :="]
        for i,s in enumerate(slots):
            tier_lines.append(("  if " if i==0 else "  else if ")+
                'label == "'+s+'" then '+str(int(s in labels)))
        tier_lines.append("  else 0")
        preference="\n".join(tier_lines)+"""

/-- Source-bound role preferences: the original typed solver still decides all
applications and every residual premise; no proof text is injected. -/
def focusedRules (label : String) (tier : Nat) (rules : Array Name) : Array Name := Id.run do
  if tier == 0 then return rules
  let keys : Array String :=
    if label == "left_fixed" then
      #["p4Q2PZ37AVL_quot_fixed_of_support", "p4Q2PZ37AVK_left_range", "p4Q2PZ37AVL_supported_fixed"]
    else if label == "right_fixed" then
      #["p4Q2PZ37AVL_quot_fixed_of_support", "p4Q2PZ37AVK_right_range", "p4Q2PZ37AVL_supported_fixed"]
    else if label == "left_coordinate_injective" then
      #["p4Q2PZ37AVL_coordinate_injective_of_project", "p4Q2PZ37AVL_global1_project",
        "p4Q2PZ37AVL_total_fixed", "p4Q2PZ37AVL_left_fixed"]
    else if label == "right_coordinate_injective" then
      #["p4Q2PZ37AVL_coordinate_injective_of_project", "p4Q2PZ37AVL_global5_project",
        "p4Q2PZ37AVL_total_fixed", "p4Q2PZ37AVL_right_fixed"]
    else if label == "genuine_edge15" then
      #["p4Q2PZ37AVL_coordinate_transport_of_project", "p4Q2PZ37AVK_genuine_transport",
        "p4Q2PZ37AVK_genuine_left_inverse", "p4Q2PZ37AVK_genuine_right_inverse",
        "p4Q2PZ37AVL_global5_project", "p4Q2PZ37AVL_total_fixed", "p4Q2PZ37AVL_right_fixed"]
    else #[]
  let mut preferred : Array Name := #[]
  for key in keys do
    for rule in rules do
      if rule.toString == "MGAP4D.MathlibAnalytic." ++ key then
        preferred := preferred.push rule
  if preferred.isEmpty then return rules
  if tier == 2 then
    for rule in rules do
      if !(preferred.contains rule) then
        preferred := preferred.push rule
  return preferred

"""
        edit("set_option pp.fullNames true in\n",preference+"set_option pp.fullNames true in\n")
        edit("  let rules ← goal.withContext (observedRules pool)\n",
             "  let allRules ← goal.withContext (observedRules pool)\n"
             "  let tier := repairTier label.getString\n"
             "  let rules := focusedRules label.getString tier allRules\n")
        edit("⟨← IO.mkRef 96, ← IO.mkRef #[]⟩",
             "⟨← IO.mkRef 96, ← IO.mkRef #[], tier != 0⟩")
        rule="full_observed_four_slot_typed_rule_focus"
    else:
        # A later complete failure may widen only the still-failing slots.
        # Never repeat an identical source or modify an already clean slot.
        new=old
        for label in sorted(labels):
            marker='label == "'+label+'" then '
            if new.count(marker+"0")==1:
                new=new.replace(marker+"0",marker+"1",1)
            elif new.count(marker+"1")==1:
                new=new.replace(marker+"1",marker+"2",1)
            else:
                raise ValueError("HOLD_BATCH_SEARCH_ALTERNATIVES_EXHAUSTED: "+label)
        rule="full_observed_residual_slot_widening"
    require(new!=old and new.count("set_option maxHeartbeats 2000000")==1,
            "R15 search edit inert or heartbeat policy changed")
    return {"old_text":old,"new_text":new,"rule":rule,
            "error":errors[0],"all_errors":errors,"affected_slots":sorted(labels),
            "expected_helper_sha256":sha(failure.helper),
            "observed_source_sha256":sha(failure.raw)}


R16_EXPLICIT_HELPER = "\n/-- Resolve a name from the actual local context, not a guessed value. -/\ndef r16Local (short : String) : MetaM Expr := do\n  for localDecl in (← getLCtx) do\n    if localDecl.userName == Name.mkSimple short then return localDecl.toExpr\n  throwError \"CodeAI explicit binding: missing local {short}\"\n\ndef r16Name (short : String) : Name :=\n  Name.str (Name.str (Name.mkSimple \"MGAP4D\") \"MathlibAnalytic\") short\n\ndef r16RequireClosed (e : Expr) : MetaM Expr := do\n  let e ← instantiateMVars e\n  if e.hasSorry || e.hasMVar || e.hasLevelMVar || e.hasLooseBVars then\n    throwError \"CodeAI explicit binding: unresolved expression\"\n  return e\n\ndef r16Concrete (short : String) (args : Array Expr) : MetaM Expr := do\n  let n := r16Name short\n  let info ← getConstInfo n\n  unless info.levelParams.isEmpty do\n    throwError \"CodeAI explicit binding: unexpected universe parameters {n}\"\n  let f := Lean.mkConst n\n  let mut ty ← inferType f\n  for arg in args do\n    match ty with\n    | .forallE binder domain body _ =>\n      let actual ← inferType arg\n      unless actual.equal domain || (← isDefEq actual domain) do\n        throwError \"CodeAI explicit binding: argument type differs at {n}.{binder}\"\n      ty := body.instantiate1 arg\n    | _ => throwError \"CodeAI explicit binding: excess argument at {n}\"\n  let result ← r16RequireClosed (mkAppN f args)\n  let actual ← inferType result\n  unless actual.equal ty || (← isDefEq actual ty) do\n    throwError \"CodeAI explicit binding: return type differs at {n}\"\n  return result\n\ndef r16MatrixArgs (e : Expr) : MetaM (Array Expr) := do\n  let ty ← instantiateMVars (← inferType e)\n  unless ty.isAppOfArity ``Matrix 3 do\n    throwError \"CodeAI explicit binding: expected actual matrix type\"\n  return ty.getAppArgs\n\ndef r16EqRhs (e : Expr) : MetaM Expr := do\n  let ty ← instantiateMVars (← inferType e)\n  unless ty.isAppOfArity ``Eq 3 do\n    throwError \"CodeAI explicit binding: expected equality premise\"\n  return ty.getAppArgs[2]!\n\n/-- The two audited fixed-point theorems supply the support premise; the\nactual right side of their equality determines the vector argument. -/\ndef r16TotalAt (xs : Array Expr) (t : Expr) (fixedName : String) (x : Expr) : MetaM Expr := do\n  let fixed ← r16Concrete fixedName ((xs.push t).push x)\n  let v ← r16EqRhs fixed\n  r16Concrete \"p4Q2PZ37AVL_total_fixed\" (((xs.push t).push v).push fixed)\n\ndef r16TotalForall (xs : Array Expr) (t : Expr) (fixedName : String) : MetaM Expr := do\n  let f ← r16Concrete fixedName (xs.push t)\n  let ty ← inferType f\n  match ty with\n  | .forallE _ domain _ _ =>\n    withLocalDeclD (Name.mkSimple \"avlX\") domain fun x => do\n      let h ← r16TotalAt xs t fixedName x\n      r16RequireClosed (← mkLambdaFVars #[x] h)\n  | _ => throwError \"CodeAI explicit binding: fixed-point domain unavailable\"\n\n/-- Use the actual declaration telescope. Every type/data argument is\nexplicitly bound from the current matrices, every instance is synthesized\nfrom the exact specialized domain, every premise is a checked expression.\nThis is the binder-by-binder pattern of the observed coordinate constructor. -/\ndef r16BindRoot (short : String) (values : Array (String × Expr)) : MetaM Expr := do\n  let n := r16Name short\n  let info ← getConstInfo n\n  unless info.isTheorem do\n    throwError \"CodeAI explicit binding: root is not a theorem\"\n  let axs ← Lean.collectAxioms n\n  unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do\n    throwError \"CodeAI explicit binding: root has unapproved axioms\"\n  let f ← mkConstWithFreshMVarLevels n\n  let mut ty ← inferType f\n  let mut args : Array Expr := #[]\n  for _ in [:40] do\n    match ty with\n    | .forallE binder domain body bi =>\n      let arg ← if bi.isInstImplicit then\n          synthInstance domain\n        else\n          match values.find? (fun v => Name.mkSimple v.1 == binder) with\n          | some v => pure v.2\n          | none => throwError \"CodeAI explicit binding: unobserved root binder {binder}\"\n      let arg ← r16RequireClosed arg\n      let actual ← instantiateMVars (← inferType arg)\n      let domain ← instantiateMVars domain\n      unless actual.equal domain || (← isDefEq actual domain) do\n        throwError \"CodeAI explicit binding: root argument type differs at {binder}\"\n      args := args.push arg\n      ty := body.instantiate1 arg\n    | _ => break\n  if ty.isForall then throwError \"CodeAI explicit binding: binder budget exhausted\"\n  let result ← r16RequireClosed (mkAppN f args)\n  let actual ← instantiateMVars (← inferType result)\n  let wanted ← instantiateMVars ty\n  unless actual.equal wanted || (← isDefEq actual wanted) do\n    throwError \"CodeAI explicit binding: root return type differs\"\n  return result\n\ndef r16ApplyRoot (tier : Nat) (short : String) (values : Array (String × Expr))\n    (explicit : Array Expr) : MetaM Expr := do\n  if tier == 3 then r16BindRoot short values\n  else r16RequireClosed (← mkAppM (r16Name short) explicit)\n\n/-- Specialize the typed rule graph rather than trying every rule against\na huge dependent goal. The selected root and its premise applications use\nonly actual audited declaration names and local expressions. -/\ndef r16Specialized (label : String) (tier : Nat) (goal : MVarId)\n    (tr : Trace) : MetaM Bool := goal.withContext do\n  let mut xs : Array Expr := #[]\n  for key in #[\"a\",\"b\",\"c\",\"d\",\"q\",\"j\",\"k\",\"l\",\"m\",\"s\"] do\n    xs := xs.push (← r16Local key)\n  let t ← r16Local \"t\"\n  let tv ← mkAppM (Name.str (Name.mkSimple \"Fin\") \"val\") #[t]\n  let localArgs := ((xs.extract 0 9).push tv).push xs[9]!\n  let proof ← if label == \"left_coordinate_injective\" || label == \"right_coordinate_injective\" then do\n    let left := label == \"left_coordinate_injective\"\n    let A ← r16Concrete (if left then \"p4Q2PZ37AVL_localMatrixL\" else \"p4Q2PZ37AVL_localMatrixR\") localArgs\n    let U ← r16Concrete (if left then \"p4Q2PZ37AVL_global1\" else \"p4Q2PZ37AVL_global5\") xs\n    let hU ← r16Concrete (if left then \"p4Q2PZ37AVL_global1_project\" else \"p4Q2PZ37AVL_global5_project\") xs\n    let D ← r16EqRhs hU\n    let h ← r16TotalForall xs t (if left then \"p4Q2PZ37AVL_left_fixed\" else \"p4Q2PZ37AVL_right_fixed\")\n    let aa ← r16MatrixArgs A\n    let ua ← r16MatrixArgs U\n    r16ApplyRoot tier \"p4Q2PZ37AVL_coordinate_injective_of_project\"\n      #[(\"ρ\",aa[0]!),(\"ι\",aa[1]!),(\"α\",ua[1]!),\n        (\"A\",A),(\"U\",U),(\"D\",D),(\"hU\",hU),(\"h\",h)] #[A,U,D,hU,h]\n  else if label == \"genuine_edge15\" then do\n    let A ← r16Concrete \"p4Q2PZ37AVL_localMatrixL\" localArgs\n    let B ← r16Concrete \"p4Q2PZ37AVL_localMatrixR\" localArgs\n    let F ← r16Concrete \"p4Q2PZ37AVL_localMatrixF\" localArgs\n    let U ← r16Concrete \"p4Q2PZ37AVL_global1\" xs\n    let V ← r16Concrete \"p4Q2PZ37AVL_global5\" xs\n    let h ← r16Concrete \"p4Q2PZ37AVK_genuine_transport\" localArgs\n    let hL ← r16Concrete \"p4Q2PZ37AVK_genuine_left_inverse\" localArgs\n    let hR ← r16Concrete \"p4Q2PZ37AVK_genuine_right_inverse\" localArgs\n    let hV ← r16Concrete \"p4Q2PZ37AVL_global5_project\" xs\n    let D ← r16EqRhs hV\n    let x ← r16Local \"x\"\n    let hx ← r16TotalAt xs t \"p4Q2PZ37AVL_right_fixed\" x\n    let aa ← r16MatrixArgs A\n    let ba ← r16MatrixArgs B\n    let ua ← r16MatrixArgs U\n    let va ← r16MatrixArgs V\n    r16ApplyRoot tier \"p4Q2PZ37AVL_coordinate_transport_of_project\"\n      #[(\"ρ\",aa[0]!),(\"ι\",aa[1]!),(\"κ\",ba[1]!),(\"α\",ua[1]!),(\"β\",va[1]!),\n        (\"A\",A),(\"B\",B),(\"F\",F),(\"U\",U),(\"V\",V),(\"D\",D),\n        (\"h\",h),(\"hL\",hL),(\"hR\",hR),(\"hV\",hV),(\"x\",x),(\"hx\",hx)]\n      #[A,B,F,U,V,D,h,hL,hR,hV,x,hx]\n  else throwError \"CodeAI explicit binding: unsupported slot {label}\"\n  let proof ← r16RequireClosed proof\n  let target ← instantiateMVars (← goal.getType)\n  let actual ← instantiateMVars (← inferType proof)\n  unless actual.equal target || (← isDefEq actual target) do\n    throwError \"CodeAI explicit binding: specialized proof target differs at {label}\"\n  goal.assign proof\n  event tr target label \"MATCH_EXPLICIT_TYPED_APPLICATION\"\n  return true\n\n"

def r16_explicit_search_edit(failure):
    """A complete residual batch selects a distinct binding policy.
    The exact previous source and all diagnostics remain evidence."""
    require_full_failure_observation(failure.record)
    errors=complete_errors(failure.record,failure.raw)
    cov=failure.record["full_source_evaluation"] if failure.record.get("failure_stage")!="direct_lean" else failure.record["direct_full_source_evaluation"]
    slots=("left_coordinate_injective","right_coordinate_injective","genuine_edge15")
    labels=set()
    for d in errors:
        matches=[s for s in slots for row in cov["rows"]
                 if row["name"]=="MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_"+s
                 and type(d.get("line")) is int
                 and (row["declaration_line"]<=d["line"]<=row["end_line"] or d["line"]==row["audit_line"])]
        msg=d.get("message","")
        require(len(matches)==1 and d.get("severity")=="error" and
                ("timeout at "+chr(96)+"whnf"+chr(96) in msg or
                 "CodeAI explicit binding:" in msg or
                 "CodeAI: no complete route for "+matches[0] in msg),
                "HOLD_UNADMITTED_EXPLICIT_BINDING_DIAGNOSTIC")
        labels.add(matches[0])
    require(labels,"no complete observed residual slots")
    old=failure.helper.decode()
    new=old
    if "def r16Specialized " not in old:
        require(labels==set(slots),"R16 initial residual scope differs")
        for label in slots:
            marker='label == "'+label+'" then 2'
            require(new.count(marker)==1,"R15 exhausted tier differs")
            new=new.replace(marker,marker[:-1]+"3",1)
        anchor="set_option pp.fullNames true in\n"
        require(new.count(anchor)==1,"R16 specialization insertion anchor differs")
        new=new.replace(anchor,R16_EXPLICIT_HELPER+anchor,1)
        anchor="  let matched ← solve goal rules facts 6 #[] tr"
        require(new.count(anchor)==1,"R16 native search dispatch differs")
        new=new.replace(anchor,
            '  let matched ← if tier >= 3 then\n'
            '    r16Specialized label.getString tier goal tr\n'
            '  else solve goal rules facts 6 #[] tr',1)
        rule="complete_residual_explicit_telescope_specialization"
    else:
        for label in sorted(labels):
            marker='label == "'+label+'" then '
            if new.count(marker+"3")==1:
                new=new.replace(marker+"3",marker+"4",1)
            elif new.count(marker+"4")==1 and all("timeout at "+chr(96)+"whnf"+chr(96) in d.get("message","") for d in errors):
                new=new.replace(marker+"4",marker+"5",1)
            else:
                raise ValueError("HOLD_EXPLICIT_BINDING_ALTERNATIVES_EXHAUSTED: "+label)
        rule="complete_residual_binding_alternative"
    require(new!=old and new.count("set_option maxHeartbeats 2000000")==1,
            "R16 repair inert or global heartbeat policy changed")
    return {"old_text":old,"new_text":new,"rule":rule,"error":errors[0],
            "all_errors":errors,"affected_slots":sorted(labels),
            "expected_helper_sha256":sha(failure.helper),"observed_source_sha256":sha(failure.raw)}

def r16_fixed_materialization(raw,routes):
    text=raw.decode()
    for row in routes:
        require(sha(row["source_term"])==row["source_term_sha256"],"inherited fixed proof term hash differs")
        marker='avl_codeai_route "'+row["slot"]+'"'
        require(text.count(marker)==1,"fixed slot source differs")
        text=text.replace(marker,"exact "+row["source_term"].replace("\n","\n    "),1)
    return text.encode()

def r16_local_budget(raw,helper):
    text=raw.decode()
    for label in ("left_coordinate_injective","right_coordinate_injective","genuine_edge15"):
        if ('label == "'+label+'" then 5') in helper.decode():
            marker="theorem p4Q2PZ37AVL_"+label
            require(text.count(marker)==1,"local heartbeat target differs")
            text=text.replace(marker,"set_option maxHeartbeats 4000000 in\n"+marker,1)
    return text.encode()

def diagnostic_helper_edit(failure):
    """Finite local structural transformations, chosen from actual error
    location and source, not a portfolio of completed mathematical proofs.
    """
    errors=complete_errors(failure.record,failure.raw)
    text=failure.helper.decode()
    scratch=failure.raw.decode().splitlines()
    if failure.stage=="search":
        return r16_explicit_search_edit(failure)
    if failure.stage=="goal_context":
        # The observed t : Fin with unresolved degree arose in a section
        # variable command using notation p := a+b+c. Materialize that
        # exact expression at the binder, without altering its domain.
        g=goal_context_before(failure.record["goal_observation"])
        old="variable (t : Fin (p+1))"
        new="variable (t : Fin (a+b+c+1))"
        require(any("t : Fin (sorry + sorry + sorry + 1)" in x for x in g)
                and text.count(old)==1 and old in scratch
                and text.count('local notation "p" => (a+b+c)')>=1,
                "HOLD_NO_ADMITTED_GOAL_CONTEXT_REPAIR")
        return {"old_text":old,"new_text":new,
                "rule":"observed_unresolved_fin_degree_expand_exact_binder",
                "error":errors[0],"expected_helper_sha256":sha(failure.helper),
                "observed_source_sha256":sha(failure.raw)}
    # Root diagnostic location must identify the actual helper line.
    for d in errors:
        line=d.get("line")
        if not isinstance(line,int) or not 1<=line<=len(scratch):
            continue
        at=scratch[line-1].strip()
        # Actual direct Lean rejected an incomplete expression after
        # semantic MCP success. Expose the exception rather than silently
        # recovering an incomplete kernel expression.
        if (failure.stage=="coordinate" and d.get("message")=="declaration uses "+chr(96)+"sorry"+chr(96)
                and d.get("origin") in ("direct_lean","real_lean_mcp")
                and (at.startswith("def p4Q2PZ37AVL_leftCoordinate") or
                     at.startswith("def p4Q2PZ37AVL_rightCoordinate"))):
            old=next((x for x in text.splitlines() if x.startswith('elab "avl_codeai_coordinate ')
                      and x.endswith(" : term => do")),None)
            block="  let (value, rendered, trace) ← construct av uv"
            if old and text.count(old)==1 and text.count(block)==1:
                first=text.index(old)
                last=text.index(block)+len(block)
                old_span=text[first:last]
                new_span=old_span.replace(" : term => do"," : term => Term.withoutErrToSorry do",1)
                new_span=new_span.replace(block,
                    '  if av.hasSorry || uv.hasSorry then\n'
                    '    throwError "CodeAI coordinate: incomplete input matrix expression"\n'
                    +block+'\n'
                    '  if value.hasSorry || (← inferType value).hasSorry then\n'
                    '    throwError "CodeAI coordinate: incomplete constructed expression"',1)
                require(text.count(old_span)==1 and old_span!=new_span,"strict elaborator edit ambiguous")
                return {"old_text":old_span,"new_text":new_span,"rule":"observed_direct_incomplete_expr",
                        "error":d,"expected_helper_sha256":sha(failure.helper),
                        "observed_source_sha256":sha(failure.raw)}
        if (failure.stage=="coordinate" and d.get("origin")=="real_lean_mcp"
                and d.get("message")=="CodeAI coordinate: incomplete input matrix expression"
                and at.startswith('avl_codeai_coordinate "')):
            start=text.index('elab "avl_codeai_coordinate ')
            old_span=text[start:]
            require("Term.elabTerm a none" in old_span and "Term.elabTerm u none" in old_span
                    and "Term.withoutErrToSorry" in old_span
                    and text.count(old_span)==1,"unexpected input-elaboration helper")
            new_span="/-- Build actual matrix applications by consuming the imported declaration\ntype one binder at a time. The input is a closed coordinate function, not\na re-elaboration of the failed section notation. -/\ndef matrixConstant (short : String) : Name :=\n  Name.str (Name.str (Name.mkSimple \"MGAP4D\") \"MathlibAnalytic\") short\n\ndef applyObservedMatrix (short : String) (args : Array Expr) : MetaM Expr := do\n  let name := matrixConstant short\n  let info ← getConstInfo name\n  unless info.levelParams.isEmpty do\n    throwError \"CodeAI matrix: unexpected universe parameters at {name}\"\n  let f := mkConst name\n  let mut ty ← inferType f\n  for arg in args do\n    match ty with\n    | .forallE binder domain body _ =>\n      let actual ← inferType arg\n      unless actual.equal domain || (← isDefEq actual domain) do\n        throwError \"CodeAI matrix: argument type mismatch at {name}.{binder}\"\n      if arg.hasSorry || arg.hasMVar || arg.hasLevelMVar || arg.hasLooseBVars then\n        throwError \"CodeAI matrix: incomplete argument at {name}.{binder}\"\n      ty := body.instantiate1 arg\n    | _ => throwError \"CodeAI matrix: excess arguments at {name}\"\n  let result := mkAppN f args\n  if ty.isForall || result.hasSorry || result.hasMVar || result.hasLevelMVar then\n    throwError \"CodeAI matrix: incomplete actual application at {name}\"\n  let actual ← inferType result\n  unless actual.equal ty || (← isDefEq actual ty) do\n    throwError \"CodeAI matrix: actual return type differs at {name}\"\n  return result\n\n/-- Use fresh explicitly bound parameters to avoid dependence on the outer\nsection elaboration state. Both matrices are formed from actual constants\nand their checked argument types. -/\ndef closedCoordinate (label : String) : MetaM (Expr × String × Array Json) := do\n  let names : Array String := #[\"avlA\",\"avlB\",\"avlC\",\"avlD\",\"avlQ\",\"avlJ\",\"avlK\",\"avlL\",\"avlM\",\"avlS\"]\n  let localName ← if label == \"leftCoordinate\" then pure \"p4Q2PZ37AVK_leftSynthesis\"\n    else if label == \"rightCoordinate\" then pure \"p4Q2PZ37AVK_rightSynthesis\"\n    else throwError \"CodeAI coordinate: unknown slot {label}\"\n  let globalName := if label == \"leftCoordinate\" then \"p4Q2PZ37AVL_global1\" else \"p4Q2PZ37AVL_global5\"\n  let declarations := names.map (fun n => (Name.mkSimple n, mkConst (Name.mkSimple \"Nat\")))\n  withLocalDeclsDND declarations fun xs => do\n    let add := mkConst (Name.str (Name.mkSimple \"Nat\") \"add\")\n    let degree := mkApp2 add (mkApp2 add xs[0]! xs[1]!) xs[2]!\n    let bound := mkApp2 add degree (mkNatLit 1)\n    let indexType := mkApp (mkConst (Name.mkSimple \"Fin\")) bound\n    withLocalDeclD (Name.mkSimple \"avlT\") indexType fun t => do\n      let tv ← mkAppM (Name.str (Name.mkSimple \"Fin\") \"val\") #[t]\n      let localArgs := ((xs.extract 0 9).push tv).push xs[9]!\n      let av ← applyObservedMatrix localName localArgs\n      let uv ← applyObservedMatrix globalName xs\n      let (value, rendered, trace) ← construct av uv\n      if value.hasSorry || (← inferType value).hasSorry then\n        throwError \"CodeAI coordinate: incomplete constructed expression\"\n      let fn ← instantiateMVars (← mkLambdaFVars (xs.push t) value)\n      if fn.hasFVar || fn.hasMVar || fn.hasLevelMVar || fn.hasLooseBVars || fn.hasSorry then\n        throwError \"CodeAI coordinate: generated function is not closed\"\n      let ty ← inferType fn\n      if ty.hasFVar || ty.hasMVar || ty.hasLevelMVar || ty.hasLooseBVars || ty.hasSorry then\n        throwError \"CodeAI coordinate: generated function type is not closed\"\n      let source := \"(fun (\" ++ String.intercalate \" \" names.toList ++\n        \" : Nat) (avlT : Fin (avlA + avlB + avlC + 1)) => \" ++ rendered ++ \")\"\n      return (fn, source, trace)\n\nelab \"avl_codeai_coordinate \" label:str \"(\" a:term \")\" \"(\" u:term \")\" : term =>\n    Term.withoutErrToSorry do\n  let (value, rendered, trace) ← withRef a <| withRef u <| closedCoordinate label.getString\n  let row := Json.mkObj [(\"slot\",toJson label.getString),\n    (\"status\",toJson \"KERNEL_COORDINATE_GENERATED\"),\n    (\"type_expr\",toJson (reprStr (← inferType value))),\n    (\"value_expr\",toJson (reprStr value)),(\"source_term\",toJson rendered),\n    (\"bindings\",toJson trace)]\n  logInfo m!\"CODEAI_COORDINATE_TERM {row.compress}\"\n  return value\nend AVLNativeCoordinate\n"
            require(old_span!=new_span,"inert closed function repair")
            return {"old_text":old_span,"new_text":new_span,
                    "rule":"observed_incomplete_matrix_use_closed_kernel_application",
                    "error":d,"expected_helper_sha256":sha(failure.helper),
                    "observed_source_sha256":sha(failure.raw)}
        if (failure.stage=="coordinate" and d.get("origin")=="real_lean_mcp"
                and d.get("message","").startswith("Ambiguous term\n  mkConst\n")
                and "Term.mkConst" in d["message"] and "Lean.mkConst" in d["message"]
                and re.search(r"(?<![\w.])mkConst\b",at)):
            # Same pure Expr constructor throughout this bounded MetaM helper.
            # Bind every reported position to the actual helper before changing
            # the four identical constructor sites, not unrelated identifiers.
            reported=[x for x in errors if x.get("message","").startswith("Ambiguous term\n  mkConst\n")
                      and "Term.mkConst" in x["message"] and "Lean.mkConst" in x["message"]]
            require(reported and all(isinstance(x.get("line"),int) and 1<=x["line"]<=len(scratch)
                    and scratch[x["line"]-1] in text.splitlines()
                    and re.search(r"(?<![\w.])mkConst\b",scratch[x["line"]-1])
                    for x in reported),"ambiguous constant observation not bound to helper")
            require("def applyObservedMatrix " in text and "def closedCoordinate " in text,
                    "constructor context not observed")
            new_text,count=re.subn(r"(?<![\w.])mkConst\b","Lean.mkConst",text)
            require(0<count<=4 and new_text!=text,"constructor replacement inventory differs")
            return {"old_text":text,"new_text":new_text,
                    "rule":"observed_ambiguous_mkConst_qualify_pure_expr_constructor",
                    "error":d,"expected_helper_sha256":sha(failure.helper),
                    "observed_source_sha256":sha(failure.raw)}
        if d.get("message")=="Unknown identifier "+chr(96)+"liftIO"+chr(96):
            if failure.stage=="coordinate":
                old='  liftIO <| IO.println ("CODEAI_COORDINATE_TERM " ++ row.compress)'
                new='  logInfo m!"CODEAI_COORDINATE_TERM {row.compress}"'
            elif failure.stage=="search" and at.startswith("liftIO <|"):
                old=next((x for x in text.splitlines() if x.strip()==at),None)
                new=old.replace("liftIO <| ","",1) if old else None
            elif failure.stage=="search" and "← liftIO " in at:
                old=next((x for x in text.splitlines() if x.strip()==at),None)
                new=old.replace("← liftIO ","← ",1) if old else None
            else:
                continue
            if old and new and old.strip()==at and text.count(old)==1:
                return {"old_text":old,"new_text":new,"rule":"observed_unknown_liftIO",
                        "error":d,"expected_helper_sha256":sha(failure.helper),
                        "observed_source_sha256":sha(failure.raw)}
    raise ValueError("HOLD_NO_ADMITTED_STRUCTURAL_REPAIR: "+str(errors[0].get("message"))[:500])

def native_helper_repair(root,pack,failure,out,cid):
    output=out
    cfg=pack["codeai_repair"]
    ctx=warm.snapshot(root,pack)
    require(pack["codeai_pin"]==warm.PIN,"CodeAI pin differs")
    errors=complete_errors(failure.record,failure.raw)
    native_files={k:v for k,v in ctx.items() if canonical_text(v)}
    target=str(Path(cfg["candidate_path"]).parent/"runtime_generated"/(cid+".lean.txt"))
    require(target not in native_files and not (root/target).exists(),"repair target already exists")
    now = int(time.time())
    td = obs.canonical_digest({"lean":ctx["lean-toolchain"],"manifest":ctx["lake-manifest.json"]})
    repair_context={"stage":failure.stage,"terminal_observation":failure.record,
                    "failed_helper_utf8":failure.helper.decode(),"failed_helper_sha256":sha(failure.helper),
                    "actual_failed_source_sha256":sha(failure.raw),"observed_diagnostics":errors,
                    "baseline_blobs":pack["baseline_blobs"]}
    repair_digest=obs.canonical_digest(repair_context)
    intent_text=("Repair the exact observed CodeAI generator obstruction, not the mathematical target. "
                 "The native provider must select a bounded helper edit from the actual failing phase; direct Lean errors remain available after MCP success. "
                 +json.dumps(repair_context,ensure_ascii=False,sort_keys=True,separators=(",",":")))
    intent = obs.seal({
        "intent_id":"PZ37AVL-R16-generator-repair","source_actor_id":"itakura-hidetoshi",
        "source_channel":"ChatGPT user continuation; request to use KuuOS CodeAI",
        "intent_revision":"r9-generator-from-mcp-observation",
        "requirements":["Preserve original shared-channel projectors and genuine quotient edge 1--5",
                        "Resolve matrix type elaboration using certified AVK functions and real internal observations",
                        "Feed direct and MCP failure observations into bounded CodeAI repair; verify only new candidates"],
        "assumptions":["AVK canonical cache is independently certified",
                       "Actual generator input and terminal failing-phase diagnostics are hash-bound",
                       "Helper edit is restricted to the observed diagnostic line"],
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
        "session_id":"avl-r9-generator-"+uuid.uuid4().hex,"nonce_digest":sha(uuid.uuid4().bytes),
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
        "requirement_trace_ids":["AVL:actual-AVI-AVK-edge15","AVL:exact-generator-diagnostic",
                                 "AVK:exact-synthesis-index"],
        "test_plan_ids":["direct-pinned-Lean","real-Lean-MCP","independent-exact-source-CI"],
        "risk_labels":["formal_proof"],"unresolved_candidate_questions":[],
        "prior_candidate_digests":[],"prior_producer_session_ids":[]
    },synth.REQUEST_DIGEST_FIELD)
    sp=synth.seal({
        "allowed_provider_ids":["observed_generator_repair"],"maximum_provider_calls":1,
        "maximum_raw_output_bytes":60000,"maximum_intent_bytes":262144,
        "maximum_repository_snapshot_bytes":262144,"maximum_proposals":1,
        "evaluation_epoch":now,"maximum_response_age":3600,"maximum_request_age":3600,
        "allowed_repository_path_prefixes":sorted(native_files),"forbidden_repository_path_prefixes":[]
    },synth.POLICY_DIGEST_FIELD)

    chosen={}
    def generate(prompt):
        require(prompt["repository_files"]==native_files and prompt["intent_text"]==intent_text,
                "native repair prompt differs")
        # The candidate is generated only when the actual CodeAI provider is called.
        current=diagnostic_helper_edit(failure)
        require(current["expected_helper_sha256"]==sha(failure.helper),
                "observed repair rule changed")
        old=failure.helper.decode()
        require(old.count(current["old_text"])==1,"repair edit is ambiguous")
        new=old.replace(current["old_text"],current["new_text"],1)
        require(new!=old and canonical_text(new),"inert/noncanonical edit")
        proposal={"proposal_id":"AVL-"+cid,"candidate_revision":"r1",
                  "edits":[{"path":target,"operation":"add","new_content":new}],
                  "risk_labels":["formal_proof"],"unresolved_candidate_questions":[]}
        chosen.update({"source":new,"proposal":proposal,"rule":current})
        return {"provider_response_id":"avl-"+cid+"-diagnostic-provider",
                "producer_session_id":observation["session_id"]+"-repair",
                "response_created_epoch":now,"raw_output":json.dumps(proposal,ensure_ascii=False),
                "claims_authority":False,"hides_uncertainty":False,"bypasses_governance":False,
                "evidence_missing":False}
    result=synth.build_codeai_autonomous_structured_edit_synthesis(
        source_observation_receipt=src.receipt,repository_files=native_files,
        synthesis_request=request,
        provider_adapters=[synth.ProviderAdapter("avl-r16-feedback","observed_generator_repair",
                                                 "bounded-exact-diagnostic-edit",generate)],
        synthesis_policy=sp,candidate_policy=pp)
    warm.write_json(out/"native-repair-synthesis.json",asdict(result))
    require(result.status=="ready" and len(result.candidates)==1 and
            [v.boundary_status for v in result.attempts]==["CANDIDATE"],
            "native diagnostic synthesis blocked: "+repr(result.issues))
    require(not result.receipt["candidate_selected"] and not result.receipt["execution_authority_granted"],
            "native candidate boundary differs")
    candidate=result.candidates[0]
    rendered,accounting,issues=render_unified_diff(native_files,chosen["proposal"]["edits"])
    require(not issues and rendered==candidate.patch_artifact and accounting["added_paths"]==[target],
            "native patch differs")
    lines=candidate.patch_artifact.splitlines()
    hunks=[i for i,x in enumerate(lines) if x.startswith("@@ ")]
    require(len(hunks)==1 and all(x.startswith("+") for x in lines[hunks[0]+1:]),"patch shape differs")
    emitted=("\n".join(x[1:] for x in lines[hunks[0]+1:])+"\n").encode()
    require(emitted==chosen["source"].encode() and emitted!=failure.helper,"native repair bytes differ")
    (out/"GeneratedHelper.lean.txt").write_bytes(emitted)
    repair={"stage":failure.stage,"candidate_id":cid,"prior_source_sha256":sha(failure.raw),
            "prior_helper_sha256":sha(failure.helper),"new_helper_sha256":sha(emitted),
            "actual_error":chosen["rule"]["error"],"all_observed_errors":chosen["rule"].get("all_errors",errors),
            "affected_slots":chosen["rule"].get("affected_slots",[]),"repair_rule":chosen["rule"]["rule"],
            "observation_origin":chosen["rule"]["error"]["origin"],
            "native_status":result.status,
            "native_receipt_digest":obs.canonical_digest(result.receipt),
            "candidate_selected":False,"authority_granted":False}
    warm.write_json(out/"repair-transition.json",repair)
    print("CODEAI_INTERNAL_REPAIR_GENERATED "+json.dumps(repair,ensure_ascii=False,sort_keys=True),flush=True)
    return emitted,repair

def native_proof_repair(client,rec,path,raw,out):
    """Observe all diagnostic sites on the same source, then combine only
    disjoint admitted edits. If any site is unadmitted, retain all evidence
    and do not advance a partially repaired mathematical candidate."""
    require_full_failure_observation(rec)
    errors=complete_errors(rec,raw)
    source=raw.decode()
    groups={}
    blocked=[]
    for err in errors:
        line=choose_tactic_line(source,err.get("line"))
        if type(line) is not int or line<=0:
            blocked.append({"diagnostic":err,"reason":"NO_DATA: no local tactic"})
        else:
            groups.setdefault(line,[]).append(err)
    rel=str(path.relative_to(client.root))
    edits=[]
    for line,diags in sorted(groups.items()):
        site=out/("line-"+str(line))
        site.mkdir(parents=True,exist_ok=False)
        try:
            goal=query(client,"lean_goal",{"file_path":rel,"line":line},site/"goal.json")
            trials=query(client,"lean_multi_attempt",{"file_path":rel,"line":line,
                "snippets":["assumption","simp","aesop"]},site/"trials.json")
            warm.require_exact_source(path,sha(raw))
            data={"source_sha256":sha(raw),"errors":diags,"target_tactic_line":line,
                  "lean_multi_attempt":trials.get("items"),"full_source_examined":True}
            rule=mcp_tactic_provider(source,[data])
            # Validate each independent local edit against the original source.
            patch_source(source,rule)
            edits.append({"line":line,"patch":rule,"diagnostics":diags,
                          "goal_digest":sha(json.dumps(goal,sort_keys=True)),
                          "trial_digest":sha(json.dumps(trials,sort_keys=True))})
        except Exception as exc:
            blocked.append({"line":line,"diagnostics":diags,"reason":type(exc).__name__+": "+str(exc)[:1000]})
    warm.write_json(out/"batch-proof-observation.json",{"source_sha256":sha(raw),
        "all_errors":errors,"edits":edits,"unadmitted":blocked})
    require(not blocked and edits,"HOLD_BATCH_PROOF_REPAIR_INCOMPLETE")
    require(len({x["patch"]["old_text"] for x in edits})==len(edits),
            "HOLD_OVERLAPPING_PROOF_REPAIRS")
    patched=source
    for x in sorted(edits,key=lambda x:x["line"],reverse=True):
        p=dict(x["patch"],expected_sha256=sha(patched))
        patched=patch_source(patched,p)
    patched=patched.encode()
    require(patched!=raw and warm.source_contract(source)==warm.source_contract(patched.decode()),
            "native batch proof repair changed target")
    receipt={"patches":edits,"all_errors":errors,"observed_source_sha256":sha(raw),
             "result_sha256":sha(patched)}
    warm.write_json(out/"repair-transition.json",receipt)
    return patched,receipt

def retry_observed_stage(invoke,repair,initial,attempt_limit):
    current=initial
    for attempt in range(attempt_limit):
        try:
            return invoke(current,attempt)
        except StageFailure as failure:
            if attempt+1==attempt_limit:
                raise ValueError("HOLD_STAGE_REPAIR_BUDGET_EXHAUSTED: "+failure.stage) from failure
            replacement=repair(failure)
            require(isinstance(replacement,bytes) and replacement!=failure.helper,
                    "HOLD_INERT_REPAIR")
            current=replacement
    raise ValueError("HOLD_STAGE_REPAIR_BUDGET_EXHAUSTED")

def recall_full_evaluation_checkpoint(root,pack,group,template,parent,out):
    cfg=pack["codeai_repair"]
    warm.snapshot(root,pack)
    eraw=(root/cfg["full_evaluation_checkpoint_path"]).read_bytes()
    require(warm.blob(eraw)==cfg["full_evaluation_checkpoint_blob"],"R13 evidence blob differs")
    ev=json.loads(eraw)
    require(ev["source_head"]=="a213b572925eae60b09bbd2c55df055f84b0db65" and
            ev["run_id"]==47023632282 and ev["job_id"]==143971212196 and ev["artifact_id"]==15679933552 and
            ev["artifact_bytes_reobserved"] is True and ev["artifact_digest"]==
            "sha256:e5ff732dc83bf7da380c87a7c264c7249a70233a655a39c814ce029310668c58" and
            ev["baseline_commit"]==pack["baseline_commit"] and ev["baseline_tree"]==cfg["baseline_tree"],
            "R13 incomplete full-source lineage differs")
    require(ev["complete_source_evaluation"] is False and ev["actual_partial_mcp"]["partial"] is True and
            ev["actual_partial_mcp"]["timed_out"] is True and
            ev["terminal_observation"]["direct_called"] is False and
            ev["terminal_observation"]["gate_order"]==["real_lean_mcp"],
            "R13 incomplete observation classification differs")
    materialized=(root/cfg["full_evaluation_materialized_path"]).read_bytes()
    oldhelper=(root/cfg["full_evaluation_old_helper_path"]).read_bytes()
    oldsource=(root/cfg["full_evaluation_old_source_path"]).read_bytes()
    for data,key,member in [(materialized,"full_evaluation_materialized_blob","internal-repair/R1/GeneratedHelper.lean.txt"),
                            (oldhelper,"full_evaluation_old_helper_blob","internal-repair/R4/GeneratedHelper.lean.txt"),
                            (oldsource,"full_evaluation_old_source_blob","kernel-search-3/observation/Candidate.lean")]:
        require(warm.blob(data)==cfg[key] and sha(data)==ev["artifact_member_sha256"][member],
                "R13 archived member differs: "+member)
    require(sha(oldsource)==ev["terminal_observation"]["sha256"] and
            len(oldsource.decode().splitlines())==ev["source_line_count"]==668 and
            [x["name"] for x in ev["source_declarations"]]==group["declarations"],
            "R13 exact full source scope differs")
    original_mat,gen,_,_=recall_coordinate_checkpoint(root,pack,group,template,parent,
                                                      out/"coordinate-checkpoint")
    require(gen==ev["coordinate_generation"] and
            original_mat.decode().replace("variable (t : Fin (p+1))",
                                           "variable (t : Fin (a+b+c+1))").encode()==materialized,
            "R13 materialized goal context lineage differs")
    require(warm.source_contract(materialized.decode())==warm.source_contract(template.decode()),
            "R13 proof target contract differs")
    goal=ev["goal_selection"]
    require(goal["status"]=="MCP_GOAL_ROUTE_OBSERVED" and goal["goal_field"]=="goals_before" and
            goal["direct_route_found"] is True and "t : Fin (a + b + c + 1)" in goal["goal_excerpt"],
            "R13 goal and trial observation differs")
    require(render_search_source(root,materialized,pack,goal["rule_pool"],oldhelper)==oldsource,
            "R13 exact failed source reconstruction differs")
    compact=(root/Path(cfg["candidate_path"]).parent/"compact_rule_search.lean.txt").read_bytes()
    require(warm.blob(compact)=="97d7ea346e10425fe817fa064f02dd07ba5162bd","compact observer blob differs")
    old=oldhelper.decode()
    changes=[
        ('("goal", toJson (reprStr goal))','("goal_hash", toJson (toString goal.hash))'),
        ('("goal",toJson (reprStr original))','("goal_hash",toJson (toString original.hash))'),
        ('("proof_expr",toJson (reprStr proof))','("proof_expr_hash",toJson (toString proof.hash))')]
    expected=old
    for a,b in changes:
        require(a in expected,"compact trace anchor differs")
        expected=expected.replace(a,b)
    require(expected.encode()==compact and "reprStr" not in expected and
            old[old.index("partial def solve"):old.index("def observedRules")]==
            expected[expected.index("partial def solve"):expected.index("def observedRules")],
            "observation adapter changes proof search")
    require(sha(ev["partial_generated_candidate"]["source_term"])==
            ev["partial_generated_candidate"]["source_term_sha256"],"partial proof text differs")
    warm.write_json(out/"historical-incomplete-observation.json",ev)
    (out/"R13-incomplete-full-source.lean.txt").write_bytes(oldsource)
    print("CODEAI_FULL_EVALUATION_RESUME "+json.dumps({
        "historical_run":ev["run_id"],"historical_source_sha256":sha(oldsource),
        "historical_source_lines":668,"expected_declarations":len(group["declarations"]),
        "historical_complete":False,"historical_candidate_proof_slots":1,
        "compact_observation_only":True,"solver_bytes_unchanged":True,
        "mathematical_candidate_advanced":False},sort_keys=True),flush=True)
    return materialized,gen,goal,compact

def require_full_failure_observation(record):
    cov=record.get("full_source_evaluation")
    require(isinstance(cov,dict) and cov.get("complete") is True and
            cov.get("source_sha256")==record.get("sha256"),
            "HOLD_FULL_SOURCE_MCP_EVALUATION_REQUIRED_BEFORE_REPAIR")
    if record.get("failure_stage")=="direct_lean":
        cov=record.get("direct_full_source_evaluation")
        require(isinstance(cov,dict) and cov.get("complete") is True and
                cov.get("source_sha256")==record.get("sha256"),
                "HOLD_FULL_SOURCE_DIRECT_EVALUATION_REQUIRED_BEFORE_REPAIR")


def recall_r14_terminal(root,pack,group,materialized,goal,compact,out):
    cfg=pack["codeai_repair"]
    evraw=(root/cfg["r14_terminal_path"]).read_bytes()
    require(warm.blob(evraw)==cfg["r14_terminal_blob"],"R14 log receipt blob differs")
    ev=json.loads(evraw)
    require(ev["source"]=="github_workflow_job_log" and
            ev["source_head"]=="235056b6c2451b6d3a13851c7fe080e6499a6efd" and
            ev["run_id"]==47028368839 and ev["job_id"]==143986902438 and
            ev["artifact_id"]==15683890888 and ev["artifact_bytes_reobserved"] is False,
            "R14 exact terminal receipt lineage differs")
    rec=ev["record"]
    raw=render_search_source(root,materialized,pack,goal["rule_pool"],compact)
    require(rec["source_head"]==ev["source_head"] and sha(raw)==rec["sha256"]==
            "7e01a7445043e340b5c7339de7a66b3f239c9978cb1a707675e0dcd7b48e17cd" and
            len(raw.decode().splitlines())==668,"R14 failed source reconstruction differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"]
    require(cov["terminal"] and cov["partial"] is False and
            cov["still_elaborating_lines"] in (None,[]) and
            cov["accounted_declarations"]==cov["expected_declarations"]==43 and
            cov["last_audit_line"]==668 and
            [x["name"] for x in cov["rows"]]==group["declarations"] and
            sum(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for x in cov["rows"])==39 and
            rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False,
            "R14 complete failed-source evaluation differs")
    errors=complete_errors(rec,raw)
    require(len(errors)==4 and [d["line"] for d in errors]==[603,607,611,620],
            "R14 four diagnostics differ")
    require(len(cov["all_diagnostics"])==4 and
            [(x["line"],x["message"]) for x in cov["all_diagnostics"]]==
            [(x["line"],x["message"]) for x in errors],
            "R14 terminal diagnostic inventory differs")
    out.mkdir(parents=True,exist_ok=False)
    (out/"R14-failed-source.lean.txt").write_bytes(raw)
    (out/"R14-terminal-log-receipt.json").write_bytes(evraw)
    print("CODEAI_R14_TERMINAL_REUSED "+json.dumps({"source_sha256":sha(raw),
          "accounted_declarations":43,"source_lines":668,"errors":4,
          "reexecuted_old_source":False,"proof_authority":False},sort_keys=True),flush=True)
    return StageFailure("search",rec,raw,None,"",compact,out)


def recall_r15_terminal(root,pack,group,materialized,goal,compact,out):
    cfg=pack["codeai_repair"]
    evraw=(root/cfg["r15_terminal_path"]).read_bytes()
    require(warm.blob(evraw)==cfg["r15_terminal_blob"],"R15 evidence blob differs")
    ev=json.loads(evraw)
    require(ev["source_head"]=="9dd7bac206363370cfc95147dfa60be3657dcf68"
        and ev["run_id"]==47033495562 and ev["job_id"]==144003920380
        and ev["artifact_id"]==15684629055 and ev["artifact_bytes_reobserved"] is True
        and ev["artifact_sha256"]=="7ca251f724f87653c04e0148366fbe9b94d654c96848571decbd7ee9237d9a0a"
        and ev["terminal_mcp_member_sha256"]=="ecbae039e1e91b4a0c4566e78dfe4eced67b81f315f35f54a8a42d9c155ec0a2",
        "R15 artifact lineage differs")
    out.mkdir(parents=True,exist_ok=False)
    prior=recall_r14_terminal(root,pack,group,materialized,goal,compact,out/"r14")
    require(len(ev["records"])==len(ev["transitions"])==2,"R15 transition inventory differs")
    for i,(record,transition) in enumerate(zip(ev["records"],ev["transitions"])):
        edit=r15_batch_search_edit(prior)
        helper=prior.helper.decode().replace(edit["old_text"],edit["new_text"],1).encode()
        require(sha(helper)==transition["new_helper_sha256"]==
                ev["member_sha256"]["internal-repair/R"+str(i+1)+"/GeneratedHelper.lean.txt"]
                and sha(prior.raw)==transition["prior_source_sha256"]
                and sha(prior.helper)==transition["prior_helper_sha256"]
                and transition["affected_slots"]==edit["affected_slots"],
                "R15 archived helper reconstruction differs")
        raw=render_search_source(root,materialized,pack,goal["rule_pool"],helper)
        require(record["source_head"]==ev["source_head"] and sha(raw)==record["sha256"]==
                ev["member_sha256"]["kernel-search-"+str(i)+"/observation/Candidate.lean"]
                and len(raw.decode().splitlines())==725,"R15 archived source differs")
        require_full_failure_observation(record)
        cov=record["full_source_evaluation"]
        require(cov["terminal"] and cov["partial"] is False and
                cov["accounted_declarations"]==cov["expected_declarations"]==43
                and cov["last_audit_line"]==725
                and [x["name"] for x in cov["rows"]]==group["declarations"]
                and sum(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for x in cov["rows"])==40
                and record["gate_order"]==["real_lean_mcp"] and record["direct_called"] is False,
                "R15 complete failure observation differs")
        errors=complete_errors(record,raw)
        require([x["line"] for x in errors]==[664,668,677] and len(cov["all_diagnostics"])==3,
                "R15 residual diagnostics differ")
        prior=StageFailure("search",record,raw,None,"",helper,out)
        (out/("R15-helper-"+str(i+1)+".lean.txt")).write_bytes(helper)
        (out/("R15-source-"+str(i+1)+".lean.txt")).write_bytes(raw)
    routes=ev["inherited_fixed_routes"]
    require([x["slot"] for x in routes]==["left_fixed","right_fixed"]
        and all(x["status"]=="KERNEL_TERM_GENERATED" and x["goal_hash"]
                and x["proof_expr_hash"] and sha(x["source_term"])==x["source_term_sha256"] for x in routes)
        and all(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in prior.record["full_source_evaluation"]["rows"][-5:-3]),
        "R15 fixed-route observations differ")
    (out/"R15-terminal-evidence.json").write_bytes(evraw)
    print("CODEAI_R15_TERMINAL_REUSED "+json.dumps({"source_sha256":sha(prior.raw),
        "accounted_declarations":43,"residual_errors":3,"fixed_routes_reused":2,
        "historical_source_reexecuted":False,"proof_authority":False},sort_keys=True),flush=True)
    return prior,routes


def r17_reification_candidate(materialized,failed,record,fixed,residual,slots):
    """Repair only the observed source reification errors. R16 route
    expressions were produced by real MCP in a failed environment, so
    their materialized composition has NO proof authority until checked."""
    require_full_failure_observation(record)
    errors=complete_errors(record,failed)
    cov=record["full_source_evaluation"]
    require(len(errors)==2 and [d["line"] for d in errors]==[830,839] and
            len(cov["all_diagnostics"])==2 and cov["terminal"] and
            cov["partial"] is False and cov["accounted_declarations"]==43,
            "R17 complete reification error inventory differs")
    byname={row["name"].split("_",1)[1]:row for row in cov["rows"] if row["name"].startswith("MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_")}
    require([r["slot"] for r in fixed+residual]==slots and len(slots)==5,
            "R17 exact route inventory differs")
    old="(↑(p4Q2PZ37AVC_flat (a + b + c + d) q))"
    new="((p4Q2PZ37AVC_flat (a + b + c + d) q).toLinearMap)"
    text=materialized.decode()
    repairs=[]
    for i,row in enumerate(fixed+residual):
        slot=row["slot"]
        term=row["source_term"]
        require(row["status"]=="KERNEL_TERM_GENERATED" and row["goal_hash"] and
                row["proof_expr_hash"] and sha(term)==row["source_term_sha256"],
                "unbound generated route")
        declaration=byname[slot]
        require(declaration["status"]=="AXIOM_OBSTRUCTION" and
                "sorryAx" in declaration["axioms"],"R16 conditional scope differs")
        if i<2:
            d=errors[i]
            require(declaration["declaration_line"]<=d["line"]<=declaration["end_line"] and
                    "Application type mismatch" in d["message"] and
                    "Submodule.map ?m." in d["message"] and old in d["message"] and
                    term.count(old)==1 and
                    ("exact "+term.replace("\n","\n    ")) in failed.decode(),
                    "observed explicit linear-map reification anchor differs")
            corrected=term.replace(old,new,1)
            repairs.append({"slot":slot,"error":d,"observed_source_sha256":sha(failed),
                "original_term_sha256":sha(term),"reified_term_sha256":sha(corrected),
                "old_text":old,"new_text":new})
            term=corrected
        else:
            require(not declaration["diagnostics"] and
                    declaration["declaration_line"]<=row["line"]<=declaration["end_line"] and
                    row["observations"]==[{"goal_hash":row["goal_hash"],"rule":slot,"status":"MATCH_EXPLICIT_TYPED_APPLICATION"}] and
                    ('avl_codeai_route "'+slot+'"') in failed.decode(),
                    "unbound conditional residual application")
        marker="__CODEAI_SLOT_"+slot+"__"
        require(text.count(marker)==1,"R17 target slot differs")
        text=text.replace(marker,"exact "+term.replace("\n","\n    "),1)
    raw=text.encode()
    require(len(repairs)==2 and "__CODEAI_SLOT_" not in text and
            "__CODEAI_DEF_" not in text and "avl_codeai_route" not in text and
            not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",text),
            "R17 candidate incomplete or trust-bypassing")
    require(warm.source_contract(text)==warm.source_contract(materialized.decode()),
            "R17 target statement or audit contract differs")
    return raw,repairs

def recall_r16_terminal(root,pack,group,materialized,goal,compact,out):
    cfg=pack["codeai_repair"]
    raw_ev=(root/cfg["r16_terminal_path"]).read_bytes()
    require(warm.blob(raw_ev)==cfg["r16_terminal_blob"],"R16 evidence blob differs")
    ev=json.loads(raw_ev)
    require(ev["source_head"]=="58b6a65eeaf95a4bf08e103452ba0812c04fa281" and
        ev["run_id"]==47037535143 and ev["job_id"]==144017484395 and ev["artifact_id"]==15687400412 and
        ev["artifact_bytes_reobserved"] is True and
        ev["artifact_sha256"]=="79dbb349341c7fcdfba78793fe2691f97f1953b5adf2f04d613f557af7466560" and
        ev["member_sha256"]["kernel-search-0/observation/mcp-observation-1.json"]==
        "e813378917c8880d5a69fb00df3c28f79562e56dd117e702ecf2ab61bb6aa7a7",
        "R16 terminal artifact lineage differs")
    out.mkdir(parents=True,exist_ok=False)
    prior,fixed=recall_r15_terminal(root,pack,group,materialized,goal,compact,out/"r15")
    edit=r16_explicit_search_edit(prior)
    helper=prior.helper.decode().replace(edit["old_text"],edit["new_text"],1).encode()
    tr=ev["transition"]
    require(sha(helper)==tr["new_helper_sha256"]==
        ev["member_sha256"]["internal-repair/R1/GeneratedHelper.lean.txt"] and
        tr["prior_source_sha256"]==sha(prior.raw) and tr["prior_helper_sha256"]==sha(prior.helper) and
        tr["affected_slots"]==edit["affected_slots"],"R16 helper transition differs")
    failed=render_search_source(root,materialized,pack,goal["rule_pool"],helper)
    failed=r16_local_budget(r16_fixed_materialization(failed,fixed),helper)
    rec=ev["record"]
    require(sha(failed)==rec["sha256"]==ev["member_sha256"]["kernel-search-0/observation/Candidate.lean"]==
        "2c8653567745aaef650abfd2a2fe50efe50325f85ec72b6ce3edc1629ff4d267" and
        rec["source_head"]==ev["source_head"] and len(failed.decode().splitlines())==902,
        "R16 actual failed source reconstruction differs")
    require_full_failure_observation(rec)
    cov=rec["full_source_evaluation"]
    require(cov["last_audit_line"]==902 and [row["name"] for row in cov["rows"]]==group["declarations"] and
        sum(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for row in cov["rows"])==38 and
        rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False,
        "R16 full terminal scope differs")
    raw,repairs=r17_reification_candidate(materialized,failed,rec,fixed,ev["residual_routes"],cfg["slots"])
    (out/"R16-failed-source.lean.txt").write_bytes(failed)
    (out/"R16-generated-helper.lean.txt").write_bytes(helper)
    (out/"R16-terminal-evidence.json").write_bytes(raw_ev)
    (out/"R17-untrusted-reified-candidate.lean.txt").write_bytes(raw)
    receipt={"status":"CONDITIONAL_ROUTE_REIFICATION_CANDIDATE","generated_slots":5,
        "candidate_sha256":sha(raw),"candidate_blob":warm.blob(raw),
        "observed_failed_source_sha256":sha(failed),"repairs":repairs,
        "route_evidence":fixed+ev["residual_routes"],
        "historical_sources_reexecuted":False,"proof_authority":False,
        "source_promoted":False}
    warm.write_json(out/"reification-candidate.json",receipt)
    print("CODEAI_R16_CONDITIONAL_ROUTES_REUSED "+json.dumps({
        "source_sha256":sha(failed),"accounted_declarations":43,
        "direct_errors":2,"conditional_routes":5,"proof_authority":False,
        "historical_source_reexecuted":False},sort_keys=True),flush=True)
    return raw,receipt

def evaluate(root,output,pack,groups,client):
    started=time.monotonic()
    cfg=pack["codeai_repair"]
    records=[]; winners={}; transitions=[]; seen=set()
    reason=None; parent=None; goal=None; generation=None; coordinate_generation=None
    stage="initial"
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate policy differs")
    budget=cfg["max_internal_rounds"]
    require(type(budget) is int and 1<=budget<=64,"invalid bounded repair count")
    require(type(cfg["max_mcp_calls"]) is int and 1<=cfg["max_mcp_calls"]<=256,
            "invalid MCP call budget")
    require(type(cfg["max_wall_seconds"]) is int and 60<=cfg["max_wall_seconds"]<=7200,
            "invalid wall budget")
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=started+cfg["max_wall_seconds"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    def room():
        require(len(transitions)<budget and time.monotonic()<client.codeai_deadline and
                client.calls<client.codeai_mcp_limit,"HOLD_REPAIR_BUDGET_EXHAUSTED")
    print("CODEAI_INTERNAL_BUDGET "+json.dumps({"max_repair_transitions":budget,
          "max_mcp_calls":client.codeai_mcp_limit,"max_wall_seconds":cfg["max_wall_seconds"],
          "repeated_failed_source":"HOLD","unadmitted_repair":"HOLD"}),flush=True)
    def apply_repair(failure):
        require_full_failure_observation(failure.record)
        room()
        source_key=sha(failure.raw)
        require(source_key not in seen,"HOLD_REPEATED_FAILED_SOURCE")
        seen.add(source_key)
        i=len(transitions)+1
        out=output/"internal-repair"/("R"+str(i))
        out.mkdir(parents=True,exist_ok=False)
        warm.write_json(out/"failed-observation.json",failure.record)
        try:
            raw,receipt=native_helper_repair(root,pack,failure,out,"R16Helper"+str(i))
        except Exception as exc:
            warm.write_json(out/"repair-obstruction.json",{"source_sha256":source_key,
                "stage":failure.stage,"reason":type(exc).__name__+": "+str(exc)[:2000]})
            raise
        transitions.append(receipt)
        warm.write_json(output/"internal-transitions.json",transitions)
        return raw
    try:
        require(len(groups)==1 and len(groups["AVL"][1])==1,"target inventory differs")
        group,entries=groups["AVL"]
        c,template=entries[0]
        require(c["id"]=="R8Target" and cfg["mode"]=="kernel_route_generation","target mode differs")
        parent=recall_parent_observation(root,pack,output/"parent-typed-observations")
        stage="full_source_evaluation"
        materialized,coordinate_generation,goal,compact=recall_full_evaluation_checkpoint(
            root,pack,group,template,parent,output/"full-evaluation-checkpoint")
        feedback={"parent_typed_observations":parent,"mcp_goal_selection":goal,
                  "coordinate_generation":coordinate_generation,"internal_transitions":list(transitions)}
        stage="source_reification"
        raw,generation=recall_r16_terminal(root,pack,group,materialized,goal,compact,
                                      output/"r16-terminal-checkpoint")
        feedback["r17_failed_source_path"]=str(output/"r16-terminal-checkpoint"/"R16-failed-source.lean.txt")
        feedback["native_generation"]=generation
        seen.add(generation["observed_failed_source_sha256"])
        stage="generated_proof"
        for attempt in range(budget+1):
            cid="R17A"+str(attempt)
            room()
            emitted=emit_candidate(root,pack,output/"native"/cid,feedback,cid,raw)
            if attempt==0:
                transitions.append({"stage":"source_reification","observed_source_sha256":generation["observed_failed_source_sha256"],
                    "result_sha256":sha(emitted),"repair_rule":"explicit_linear_equiv_to_linear_map_all_observed_errors",
                    "affected_slots":[r["slot"] for r in generation["repairs"]],"proof_authority":False})
                feedback["internal_transitions"]=list(transitions)
                warm.write_json(output/"internal-transitions.json",transitions)
            require(emitted==raw and warm.blob(raw)!=cfg["failed_source_blob"] and sha(raw) not in seen,
                    "emission differs or repeats failed source")
            rec,ob,path,log=observe_candidate(root,client,emitted,group["declarations"],output/"AVL"/cid,cid)
            rec["baseline_commit"]=pack["baseline_commit"]
            records.append(rec)
            if rec["status"]==warm.GREEN:
                require(rec["gate_order"]==cfg["internal_gate_order"][:2] and
                        rec["mcp_gate"]=="SUCCESS" and rec["direct_gate"]=="SUCCESS",
                        "green candidate lacks ordered gates")
                green=output/"GREEN"
                green.mkdir(parents=True,exist_ok=False)
                (green/"AVL.lean").write_bytes(emitted)
                warm.require_exact_source(green/"AVL.lean",rec["sha256"])
                rec["gate_order"].append("output")
                warm.write_json(green/"receipt.json",rec)
                print("CODEAI_GREEN_OUTPUT "+json.dumps({"candidate":cid,
                    "sha256":rec["sha256"],"blob":rec["blob"],
                    "gate_order":rec["gate_order"],"independent_ci_success":False},sort_keys=True),flush=True)
                winners["AVL"]=rec["sha256"]
                break
            require_full_failure_observation(rec)
            room()
            seen.add(sha(raw))
            out=output/"internal-repair"/("R"+str(len(transitions)+1))
            out.mkdir(parents=True,exist_ok=False)
            raw,repair=native_proof_repair(client,rec,path,raw,out)
            transitions.append({"stage":"generated_proof",**repair})
            feedback["native_mcp_repair"]=repair
            feedback["internal_transitions"]=list(transitions)
            warm.write_json(output/"internal-transitions.json",transitions)
        if not winners:
            raise ValueError("HOLD_FINAL_PROOF_REPAIR_BUDGET")
    except Exception as exc:
        reason="HOLD: "+stage+": "+type(exc).__name__+": "+str(exc)[:2000]
        print("CODEAI_GENERATION_OBSTRUCTION "+reason,flush=True)
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),
            "records":records,"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,
            "parent_type_observation":parent,"coordinate_generation":coordinate_generation,
            "mcp_goal_selection":goal,"native_generation":generation,
            "internal_repair_transitions":transitions,"internal_repair_count":len(transitions),
            "elapsed_candidate_seconds":round(time.monotonic()-started,3),"internal_loop_obstruction":reason,
            "independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate
raise SystemExit(warm.main())
