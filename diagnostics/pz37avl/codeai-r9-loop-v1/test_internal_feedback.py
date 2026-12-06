#!/usr/bin/env python3
"""Host-only regression of feedback control flow; never Lean certification."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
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
       "insert_helper","generate_coordinates","retry_observed_stage"}
module=ast.Module(body=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))
                         and n.name in names],type_ignores=[])
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
ns={"Path":Path,"hashlib":hashlib,"json":json,"re":re,"warm":SimpleNamespace(blob=blob)}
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
