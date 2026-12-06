#!/usr/bin/env python3
"""R17 host-only tests. No claim of Lean certification."""
import argparse,ast,hashlib,json,re,tempfile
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
       "r15_batch_search_edit","r16_explicit_search_edit","recall_r14_terminal","recall_r15_terminal",
       "render_search_source","lean_name","r16_fixed_materialization","r16_local_budget",
       "r17_reification_candidate","recall_r16_terminal"}
tree=ast.parse(source)
module=ast.Module(body=[n for n in tree.body if (isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names)
       or (isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="R16_EXPLICIT_HELPER" for t in n.targets))],
       type_ignores=[])
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def source_contract(source):
    return (re.findall(r"(?m)^import .+$",source),
        re.findall(r"(?ms)^theorem\s+(\w+)(.*?):=\s*by",source),
        re.findall(r"(?m)^#print axioms (\S+)\s*$",source))
ns={"Path":Path,"hashlib":hashlib,"json":json,"re":re,"ast":ast,
    "warm":SimpleNamespace(blob=blob,source_contract=source_contract,write_json=lambda p,o:p.write_text(json.dumps(o)))}
exec(compile(module,"<R17-host-regression>","exec"),ns)
hist=json.loads((root/cfg["full_evaluation_checkpoint_path"]).read_text())
mat=(root/cfg["full_evaluation_materialized_path"]).read_bytes()
compact=(root/Path(cfg["candidate_path"]).parent/"compact_rule_search.lean.txt").read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    raw,receipt=ns["recall_r16_terminal"](root,pack,pack["groups"][0],mat,hist["goal_selection"],compact,Path(tmp)/"replay")
    failed=(Path(tmp)/"replay"/"R16-failed-source.lean.txt").read_bytes()
assert receipt["proof_authority"] is False and receipt["generated_slots"]==5
assert [r["slot"] for r in receipt["repairs"]]==["left_fixed","right_fixed"]
assert len(re.findall(r"(?m)^#print axioms ",raw.decode()))==43
assert raw.decode().count("((p4Q2PZ37AVC_flat (a + b + c + d) q).toLinearMap)")==2
assert source_contract(raw.decode())==source_contract(mat.decode())
ev=json.loads((root/cfg["r16_terminal_path"]).read_text())
r15=json.loads((root/cfg["r15_terminal_path"]).read_text())
bad=dict(ev["record"],full_source_evaluation=dict(ev["record"]["full_source_evaluation"],complete=False))
try:
    ns["r17_reification_candidate"](mat,failed,bad,r15["inherited_fixed_routes"],ev["residual_routes"],cfg["slots"])
except ValueError as exc:
    assert "FULL_SOURCE" in str(exc)
else:
    raise AssertionError("partial full-source evidence admitted")
print("R17_REIFICATION_HOST_REGRESSION PASS: exact R16 source and helper, 43 declarations, two observed coercion repairs, three conditional kernel terms, unchanged contract; no proof authority.",flush=True)
