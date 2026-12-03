#!/usr/bin/env python3
"""R15 host-only regression on the exact R14 terminal observation."""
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
       "r15_batch_search_edit","diagnostic_helper_edit","recall_r14_terminal","render_search_source","lean_name"}
tree=ast.parse(source)
module=ast.Module(body=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))
                       and n.name in names],type_ignores=[])
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
ns={"Path":Path,"hashlib":hashlib,"json":json,"re":re,"ast":ast,
    "warm":SimpleNamespace(blob=blob)}
exec(compile(module,"<R15-host-regression>","exec"),ns)
hist=json.loads((root/cfg["full_evaluation_checkpoint_path"]).read_text())
mat=(root/cfg["full_evaluation_materialized_path"]).read_bytes()
compact=(root/Path(cfg["candidate_path"]).parent/"compact_rule_search.lean.txt").read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    f=ns["recall_r14_terminal"](root,pack,pack["groups"][0],mat,hist["goal_selection"],compact,Path(tmp)/"replay")
rule=ns["diagnostic_helper_edit"](f)
assert rule["rule"]=="full_observed_four_slot_typed_rule_focus"
assert rule["affected_slots"]==["genuine_edge15","left_coordinate_injective","right_coordinate_injective","right_fixed"]
assert len(rule["all_errors"])==4 and rule["old_text"].encode()==compact
assert rule["new_text"].count("set_option maxHeartbeats 2000000")==1
assert 'label == "left_fixed" then 0' in rule["new_text"]
assert "local_intro_early" in rule["new_text"] and "focusedRules" in rule["new_text"]
new=rule["new_text"].encode()
raw=ns["render_search_source"](root,mat,pack,hist["goal_selection"]["rule_pool"],new)
assert raw!=f.raw
# Incomplete coverage may not generate any repair.
bad=dict(f.record,full_source_evaluation=dict(f.record["full_source_evaluation"],complete=False))
try:
    ns["diagnostic_helper_edit"](ns["StageFailure"]("search",bad,f.raw,None,"",compact,None))
except ValueError as exc:
    assert "FULL_SOURCE" in str(exc)
else:
    raise AssertionError("partial coverage admitted")
# An unclassified second diagnostic prevents even the admitted first edit.
bad=json.loads(json.dumps(f.record))
bad["mcp_observation"]["errors"][1]["message"]="unadmitted independent error"
try:
    ns["diagnostic_helper_edit"](ns["StageFailure"]("search",bad,f.raw,None,"",compact,None))
except ValueError as exc:
    assert "UNADMITTED" in str(exc)
else:
    raise AssertionError("partially repaired batch advanced")
print("R15_BATCH_SEARCH_HOST_REGRESSION PASS: exact R14 43/43 terminal input, all four diagnostics, no repeated proof run, partial/unadmitted batch blocked. Not Lean certification.",flush=True)
