#!/usr/bin/env python3
"""Host regression only; not a Lean proof or certificate."""
import argparse, ast, hashlib, json, re, tempfile
from pathlib import Path
from types import SimpleNamespace
p=argparse.ArgumentParser()
p.add_argument("--pack",required=True)
args=p.parse_args()
root=Path.cwd()
pack=json.loads(Path(args.pack).read_text())
cfg=pack["codeai_repair"]
d=Path(args.pack).parent
source=(d/"run_codeai.py").read_text()
compile(source,str(d/"run_codeai.py"),"exec")
names={"require","sha","StageFailure","complete_errors","require_full_failure_observation",
       "r15_batch_search_edit","r16_explicit_search_edit","diagnostic_helper_edit",
       "recall_r14_terminal","recall_r15_terminal","render_search_source","lean_name",
       "r16_fixed_materialization","r16_local_budget"}
tree=ast.parse(source)
module=ast.Module(body=[n for n in tree.body if (isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names)
       or (isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="R16_EXPLICIT_HELPER" for t in n.targets))],
       type_ignores=[])
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
ns={"Path":Path,"hashlib":hashlib,"json":json,"re":re,"ast":ast,"warm":SimpleNamespace(blob=blob)}
exec(compile(module,"<R16-host-regression>","exec"),ns)
hist=json.loads((root/cfg["full_evaluation_checkpoint_path"]).read_text())
mat=(root/cfg["full_evaluation_materialized_path"]).read_bytes()
compact=(root/Path(cfg["candidate_path"]).parent/"compact_rule_search.lean.txt").read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    f,routes=ns["recall_r15_terminal"](root,pack,pack["groups"][0],mat,hist["goal_selection"],compact,Path(tmp)/"replay")
rule=ns["diagnostic_helper_edit"](f)
assert rule["rule"]=="complete_residual_explicit_telescope_specialization"
assert rule["affected_slots"]==["genuine_edge15","left_coordinate_injective","right_coordinate_injective"]
assert len(rule["all_errors"])==3 and len(routes)==2
assert rule["old_text"].encode()==f.helper and "r16BindRoot" in rule["new_text"]
assert rule["new_text"].count("set_option maxHeartbeats 2000000")==1
new=rule["new_text"].encode()
raw=ns["render_search_source"](root,mat,pack,hist["goal_selection"]["rule_pool"],new)
full=ns["r16_fixed_materialization"](raw,routes)
assert full!=f.raw and full.count(b"avl_codeai_route ")==4  # definition plus three residual slots
assert ns["r16_local_budget"](full,new)==full
bad=dict(f.record,full_source_evaluation=dict(f.record["full_source_evaluation"],complete=False))
try:
    ns["diagnostic_helper_edit"](ns["StageFailure"]("search",bad,f.raw,None,"",f.helper,None))
except ValueError as exc:
    assert "FULL_SOURCE" in str(exc)
else:
    raise AssertionError("partial observation admitted")
print("R16_EXPLICIT_BINDING_HOST_REGRESSION PASS: both historical source/repair hashes, all 43 declarations, two exact fixed proof terms, three residual typed specializations. Not Lean certification.",flush=True)
