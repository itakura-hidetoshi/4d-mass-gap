#!/usr/bin/env python3
"""R16B: fix only documentation line interpreted by the lexical contract scanner."""
import hashlib
import json
from pathlib import Path
import sys
P16=Path("diagnostics/pz37avl/codeai-r16-specialized-rule-application-v1")
PB=Path("diagnostics/pz37avl/codeai-r16b-contract-lexical-repair-v1")
def blob_bytes(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
original=(P16/"specialize_rules.lean.txt").read_bytes()
corrected=(PB/"specialize_rules.lean.txt").read_bytes()
assert blob_bytes(original)=="7d1855984dcce2249ceaa7072a87c5518ed58a64"
a=b"theorem or assumed residual proposition is introduced. -/"
b=b"declaration or assumed residual proposition is introduced. -/"
assert original.count(a)==1 and corrected==original.replace(a,b,1)
assert corrected.replace(b,a,1)==original
ev=json.loads((PB/"R16-host-failure.json").read_text())
assert ev["source_head"]=="60bc172538bb8286e2b5fcac07c44df6ded39acc" and ev["run_id"]==47057626697 and ev["job_id"]==144084952692
assert any("ValueError: R16 target contract changed" in line for line in ev["actual_log_lines"])
assert ev["direct_lean_executed"] is False and ev["real_mcp_executed"] is False
script=(P16/"run_codeai.py").read_bytes()
assert blob_bytes(script)=="bec0e507bfb84e5e0390cfae061dab2a970fdcd0"
tail='\nif "--r16-host-regression" in sys.argv:\n    r16_host_regression()\nelse:\n    warm.evaluate=evaluate\n    raise SystemExit(warm.main())\n'
s=script.decode()
assert s.endswith(tail)
exec(compile(s[:-len(tail)],str(P16/"run_codeai.py"),"exec"),globals())
R16_HELPER=PB/"specialize_rules.lean.txt"
if "--r16-host-regression" in sys.argv:
    r16_host_regression()
    print("CODEAI_R16B_HOST_REGRESSION PASS: exact R16 helper except one documentation word; actual target contract preserved; not Lean certification.",flush=True)
else:
    warm.evaluate=evaluate
    raise SystemExit(warm.main())
