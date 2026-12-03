#!/usr/bin/env python3
"""Host-only regression of feedback control flow; never Lean certification."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import time
from types import SimpleNamespace

p=argparse.ArgumentParser()
p.add_argument("--pack",required=True)
args=p.parse_args()
root=Path.cwd()
pack=json.loads(Path(args.pack).read_text())
cfg=pack["codeai_repair"]
d=Path(cfg["candidate_path"]).parent
src=(d/"run_codeai.py").read_text()
compile(src,str(d/"run_codeai.py"),"exec")
tree=ast.parse(src)
names={"require","sha","StageFailure","complete_errors","diagnostic_helper_edit",
       "insert_helper","generate_coordinates","retry_observed_stage","ordered_internal_gates","direct_diagnostics","goal_probe_source","goal_context_before","take_mcp_budget","source_evaluation_inventory","mcp_source_inventory","require_full_failure_observation","render_search_source","lean_name"}
module=ast.Module(body=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))
                         and n.name in names],type_ignores=[])
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
ns={"Path":Path,"hashlib":hashlib,"json":json,"re":re,"time":time,"warm":SimpleNamespace(blob=blob)}
exec(compile(module,"<feedback-control-regression>","exec"),ns)
ev=json.loads((root/cfg["internal_failure_path"]).read_text())
helper=(d/"coordinate_kernel.lean.txt").read_bytes()
template=(root/cfg["candidate_path"]).read_bytes()
raw=ns["generate_coordinates"](root,None,template,pack,pack["groups"][0],
                              ev["parent"],Path("unused"),render_only=True)
assert ns["sha"](raw)==ev["observation"]["sha256"] and blob(raw)==ev["observation"]["blob"]
failure=ns["StageFailure"]("coordinate",ev["observation"],raw,None,"",helper,None)
rule=ns["diagnostic_helper_edit"](failure)
assert rule["rule"]=="observed_unknown_liftIO" and helper.decode().count(rule["old_text"])==1
fixed=helper.decode().replace(rule["old_text"],rule["new_text"],1).encode()
assert fixed!=helper and b'logInfo m!"CODEAI_COORDINATE_TERM' in fixed
# These are synthetic control-flow fixtures only. Two failures must generate
# two new distinct inputs before a third observed result can return.
attempts=[]; repairs=[]
def invoke(current,idx):
    attempts.append(current)
    if idx<2:
        raise ns["StageFailure"]("fixture",{},b"",None,"",current,None)
    return "fixture_complete"
def repair(f):
    repairs.append(f.helper)
    return f.helper+b"x"
assert ns["retry_observed_stage"](invoke,repair,b"a",3)=="fixture_complete"
assert attempts==[b"a",b"ax",b"axx"] and repairs==[b"a",b"ax"]
try:
    ns["retry_observed_stage"](invoke,lambda f:f.helper,b"a",3)
except ValueError as e:
    assert "INERT" in str(e)
else:
    raise AssertionError("inert repair admitted")
bad=json.loads(json.dumps(ev["observation"]))
bad["mcp_observation"]["partial"]=True
try:
    ns["diagnostic_helper_edit"](ns["StageFailure"]("coordinate",bad,raw,None,"",helper,None))
except ValueError as e:
    assert "NO_DATA" in str(e)
else:
    raise AssertionError("partial MCP observation admitted")
print("CODEAI_FEEDBACK_CONTROL_REGRESSION PASS: exact failed-source replay-free reconstruction; diagnostic rule; two synthetic repair transitions; inert rejection; partial rejection. Not actual Lean certification.",flush=True)

# Exact observed R9 evidence: successful semantic MCP, failed direct Lean.
r9=json.loads((root/cfg["direct_failure_path"]).read_text())
r9helper=(root/cfg["emitted_r9_helper_path"]).read_bytes()
assert blob(r9helper)==cfg["emitted_r9_helper_blob"]
assert ns["sha"](r9helper)==r9["emitted_helper_source_binding"]["sha256"]
r9raw=ns["generate_coordinates"](root,None,template,pack,pack["groups"][0],
                                 r9["summary"]["parent_type_observation"],Path("unused"),
                                 override=r9helper,render_only=True)
assert blob(r9raw)==r9["observation"]["blob"] and ns["sha"](r9raw)==r9["observation"]["sha256"]
failure=ns["StageFailure"]("coordinate",r9["observation"],r9raw,None,"",r9helper,None)
diags=ns["complete_errors"](r9["observation"],r9raw)
assert len(diags)==2 and all(d["origin"]=="direct_lean" for d in diags)
rule=ns["diagnostic_helper_edit"](failure)
assert rule["rule"]=="observed_direct_incomplete_expr"
assert "Term.withoutErrToSorry" in rule["new_text"] and rule["old_text"]!=rule["new_text"]
# Host-only order fixtures for the exact function that the live runner uses.
trace=[]
def mcp_no():
    trace.append("mcp")
    return False
def mcp_yes():
    trace.append("mcp")
    return True
def direct_no():
    trace.append("direct")
    return "DIRECT_FAILED"
def direct_yes():
    trace.append("direct")
    return "GREEN"
gate=ns["ordered_internal_gates"]
assert gate(mcp_no,direct_yes)=="MCP_OBSTRUCTION" and trace==["mcp"]
trace.clear()
assert gate(mcp_yes,direct_no)=="DIRECT_FAILED" and trace==["mcp","direct"]
trace.clear()
assert gate(mcp_yes,direct_yes)=="GREEN" and trace==["mcp","direct"]
trace.clear()
fixture_attempt=[]
def invoke_ordered(cur,idx):
    def mcp():
        trace.append("mcp")
        return idx>0
    def direct():
        trace.append("direct")
        return "GREEN" if idx==2 else "DIRECT_FAILED"
    status=gate(mcp,direct)
    fixture_attempt.append(status)
    if status!="GREEN":
        raise ns["StageFailure"]("fixture",{},b"",None,"",cur,None)
    trace.append("output")
    return cur
def repair_ordered(f):
    trace.append("codeai")
    return f.helper+b"x"
assert ns["retry_observed_stage"](invoke_ordered,repair_ordered,b"a",3)==b"axx"
assert trace==["mcp","codeai","mcp","direct","codeai","mcp","direct","output"]
assert fixture_attempt==["MCP_OBSTRUCTION","DIRECT_FAILED","GREEN"]
print("CODEAI_MCP_FIRST_CONTROL_REGRESSION PASS: exact R9 direct feedback, MCP failure skips direct; direct failure returns to CodeAI; final output follows both gates. Synthetic control flow, not live Lean certification.",flush=True)

# Exact terminal R10 actual MCP failure. The historical helper is reconstructed
# from the actual emitted repair digest; the old failed Lean input is not run.
r10=json.loads((root/cfg["mcp_input_failure_path"]).read_text())
r10helper=(root/cfg["emitted_r10_helper_path"]).read_bytes()
assert blob(r10helper)==cfg["emitted_r10_helper_blob"]
assert ns["sha"](r10helper)==r10["emitted_helper_source_binding"]["sha256"]
r10raw=ns["generate_coordinates"](root,None,template,pack,pack["groups"][0],
                                  r10["summary"]["parent_type_observation"],Path("unused"),
                                  override=r10helper,render_only=True)
assert blob(r10raw)==r10["observation"]["blob"] and ns["sha"](r10raw)==r10["observation"]["sha256"]
assert r10["observation"]["direct_called"] is False
assert r10["observation"]["gate_order"]==["real_lean_mcp"]
f=ns["StageFailure"]("coordinate",r10["observation"],r10raw,None,"",r10helper,None)
rule=ns["diagnostic_helper_edit"](f)
assert rule["rule"]=="observed_incomplete_matrix_use_closed_kernel_application"
assert rule["error"]["origin"]=="real_lean_mcp"
assert r10helper.decode().count(rule["old_text"])==1
assert "mkLambdaFVars" in rule["new_text"] and "applyObservedMatrix" in rule["new_text"]
assert "Term.elabTerm a none" not in rule["new_text"]
new_helper=r10helper.decode().replace(rule["old_text"],rule["new_text"],1).encode()
new_raw=ns["generate_coordinates"](root,None,template,pack,pack["groups"][0],
                                  r10["summary"]["parent_type_observation"],Path("unused"),
                                  override=new_helper,render_only=True)
assert new_raw!=r10raw
print("CODEAI_R11_EXACT_OBSTRUCTION_REGRESSION PASS: R10 source/receipt identity; actual MCP error selects closed-function candidate; distinct generated input. Host-only, not Lean certification.",flush=True)

# Actual R11 MCP ambiguity determines the next distinct helper.
r11=json.loads((root/cfg["namespace_failure_path"]).read_text())
r11helper=(root/cfg["emitted_r11_helper_path"]).read_bytes()
assert blob(r11helper)==cfg["emitted_r11_helper_blob"]
assert ns["sha"](r11helper)==r11["emitted_helper_source_binding"]["sha256"]
r11raw=ns["generate_coordinates"](root,None,template,pack,pack["groups"][0],
                                  r11["summary"]["parent_type_observation"],Path("unused"),
                                  override=r11helper,render_only=True)
assert blob(r11raw)==r11["observation"]["blob"] and ns["sha"](r11raw)==r11["observation"]["sha256"]
assert r11["observation"]["direct_called"] is False
rule=ns["diagnostic_helper_edit"](ns["StageFailure"]("coordinate",r11["observation"],r11raw,None,"",r11helper,None))
assert rule["rule"]=="observed_ambiguous_mkConst_qualify_pure_expr_constructor"
assert rule["old_text"]==r11helper.decode() and rule["new_text"].count("Lean.mkConst ")==4
assert not re.search(r"(?<![\w.])mkConst\b",rule["new_text"])
assert rule["new_text"].replace("Lean.mkConst ","mkConst ")==r11helper.decode()
print("CODEAI_R12_NAMESPACE_REGRESSION PASS: exact R11 evidence and four constructor qualifications; no target change. Host-only, not live Lean certification.",flush=True)

# Verified historical coordinate checkpoint: the rendered template is exactly
# the saved artifact bytes. This regression does not rerun the old proof.
cp=json.loads((root/cfg["coordinate_checkpoint_path"]).read_text())
mat=(root/cfg["materialized_checkpoint_path"]).read_bytes()
assert blob(mat)==cfg["materialized_checkpoint_blob"]==cp["materialized_template_blob"]
assert ns["sha"](mat)==cp["coordinate_generation"]["output_template_sha256"]
probe=ns["goal_probe_source"](mat,cfg)
assert ns["sha"](probe)==cp["goal_observation"]["reconstructed_input_sha256"]
goals=ns["goal_context_before"](cp["goal_observation"])
assert len(goals)==1 and "t : Fin (sorry + sorry + sorry + 1)" in goals[0]
record={"sha256":ns["sha"](probe),"failure_stage":"goal_context","goal_observation":cp["goal_observation"]}
rule=ns["diagnostic_helper_edit"](ns["StageFailure"]("goal_context",record,probe,None,"",mat,None))
assert rule["rule"]=="observed_unresolved_fin_degree_expand_exact_binder"
assert rule["old_text"]=="variable (t : Fin (p+1))"
assert rule["new_text"]=="variable (t : Fin (a+b+c+1))"
new=mat.decode().replace(rule["old_text"],rule["new_text"],1)
assert new!=mat.decode()
# Exercise more than four actual control transitions in a synthetic fixture.
seen=[];repair_calls=[]
def longer(current,idx):
    seen.append(current)
    if idx<9: raise ns["StageFailure"]("fixture",{},b"",None,"",current,None)
    return current
def regenerate(f):
    repair_calls.append(f.helper)
    return f.helper+b"x"
assert ns["retry_observed_stage"](longer,regenerate,b"a",cfg["max_internal_rounds"]+1)==b"a"+b"x"*9
assert len(repair_calls)==9 and len(set(seen))==10
assert cfg["max_internal_rounds"]==32 and cfg["max_mcp_calls"]==128 and cfg["max_wall_seconds"]==5400
client=SimpleNamespace(calls=0,codeai_mcp_limit=128,codeai_deadline=time.monotonic()+60)
for _ in range(128): ns["take_mcp_budget"](client)
assert client.calls==128
try: ns["take_mcp_budget"](client)
except ValueError as exc: assert "MCP_CALL_BUDGET" in str(exc)
else: raise AssertionError("MCP call cap not enforced")
print("CODEAI_R13_EXTENDED_FEEDBACK_REGRESSION PASS: verified artifact template identity; observed goal context repair; 9 distinct synthetic repair transitions; 128-call cap. Host-only, not live Lean certification.",flush=True)

# Real historical incomplete source: exact reconstruction and observation-only edit.
r13=json.loads((root/cfg["full_evaluation_checkpoint_path"]).read_text())
mat=(root/cfg["full_evaluation_materialized_path"]).read_bytes()
oldh=(root/cfg["full_evaluation_old_helper_path"]).read_bytes()
olds=(root/cfg["full_evaluation_old_source_path"]).read_bytes()
assert blob(olds)==cfg["full_evaluation_old_source_blob"]
assert ns["sha"](olds)==r13["terminal_observation"]["sha256"]
assert len(olds.decode().splitlines())==668
ns["ast"]=ast
assert ns["render_search_source"](root,mat,pack,r13["goal_selection"]["rule_pool"],oldh)==olds
newh=(d/"compact_rule_search.lean.txt").read_bytes()
assert blob(newh)=="97d7ea346e10425fe817fa064f02dd07ba5162bd"
assert oldh.decode().replace('("goal", toJson (reprStr goal))','("goal_hash", toJson (toString goal.hash))').replace(
    '("goal",toJson (reprStr original))','("goal_hash",toJson (toString original.hash))').replace(
    '("proof_expr",toJson (reprStr proof))','("proof_expr_hash",toJson (toString proof.hash))').encode()==newh
assert ns["sha"](r13["partial_generated_candidate"]["source_term"])==r13["partial_generated_candidate"]["source_term_sha256"]
# Coverage fixture: an early error and a later successfully observed declaration.
names=["MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_one","MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_two"]
raw=("theorem p4Q2PZ37AVL_one : True := by\n  trivial\n"
     "theorem p4Q2PZ37AVL_two : True := by\n  trivial\n"+
     "\n".join("#print axioms "+n for n in names)+"\n").encode()
body={"success":False,"partial":False,"timed_out":False,"still_elaborating_lines":[],
      "failed_dependencies":[],"items":[
          {"severity":"error","line":2,"message":"fixture first declaration error"},
          {"severity":"info","line":5,"message":"'"+names[0]+"' depends on axioms: [sorryAx]"},
          {"severity":"info","line":6,"message":"'"+names[1]+"' does not depend on any axioms"}]}
coverage=ns["mcp_source_inventory"](raw,names,body)
assert coverage["complete"] and coverage["accounted_declarations"]==2
assert coverage["rows"][0]["status"]=="AXIOM_OBSTRUCTION"
assert coverage["rows"][1]["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"
record={"sha256":ns["sha"](raw),"full_source_evaluation":coverage,"failure_stage":"real_lean_mcp"}
ns["require_full_failure_observation"](record)
for incomplete in [dict(body,partial=True,timed_out=True,still_elaborating_lines=[[3,6]]),
                   dict(body,items=body["items"][:2])]:
    cov=ns["mcp_source_inventory"](raw,names,incomplete)
    assert not cov["complete"]
    try: ns["require_full_failure_observation"](dict(record,full_source_evaluation=cov))
    except ValueError: pass
    else: raise AssertionError("incomplete full source advanced to repair")
print("CODEAI_R14_FULL_SOURCE_REGRESSION PASS: exact historical source; compact observation only; early error plus later declaration; partial/missing coverage blocks next repair. Host-only.",flush=True)
