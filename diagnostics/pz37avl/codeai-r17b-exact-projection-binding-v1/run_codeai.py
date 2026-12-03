#!/usr/bin/env python3
"""R17B: bind the explicit projection to the precise source and certified AVK."""
import hashlib
import json
from pathlib import Path
P17=Path("diagnostics/pz37avl/codeai-r17-exact-coercion-repair-v1")
PB=Path("diagnostics/pz37avl/codeai-r17b-exact-projection-binding-v1")
def gitblob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
raw17=(P17/"run_codeai.py").read_bytes()
assert gitblob(raw17)=="16892d57e09e39b1eb89c6d9ca0ba539777f3771"
ev=json.loads((PB/"R17-host-failure.json").read_text())
assert ev["source_head"]=="ed45c0cf9cb61a529a8411e003d4298cf1c29f44" and ev["run_id"]==47060532580 and ev["job_id"]==144094684199
assert any("ValueError: explicit linear-map projection not observed" in s for s in ev["actual_log_lines"])
avc=Path("MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineTrivalentIntertwinerSpaceV5_PZ37AVC.lean").read_bytes()
avk=Path("MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineQuotientRecouplingV5_PZ37AVK.lean").read_bytes()
assert gitblob(avc)=="b421e3609806d2be85b6024cf177edd04393e68c"
assert gitblob(avk)=="ef4ca3a9166ad015657485ad3ec8d8ef630f9672"
assert "def p4Q2PZ37AVC_flat (n f : ℕ) : AVCMat n f ≃ₗ[ℝ] (Word (n+f) → ℝ) where" in avc.decode()
for name in ("left_range","right_range"):
    block=avk.decode().split("theorem p4Q2PZ37AVK_"+name+" :",1)[1].split("theorem ",1)[0]
    assert "(Sp n q s Z).map (Flat n q).toLinearMap" in block
src=raw17.decode()
anchor='        require(text.count(".toLinearMap")>=2,"explicit linear-map projection not observed")'
replacement='''        supported=text.split("theorem p4Q2PZ37AVL_supported_fixed",1)[1].split("theorem ",1)[0]
        require(text.count(".toLinearMap")==1 and "(p4Q2PZ37AVC_flat n q).toLinearMap" in supported and "hv : v ∈" in supported,"exact supported-fixed projection differs")'''
assert src.count(anchor)==1
src=src.replace(anchor,replacement,1)
assert src.replace(replacement,anchor,1)==raw17.decode()
print("CODEAI_R17B_PROJECTION_BINDING PASS: exact AVC and both AVK range statements; unchanged coercion edit.",flush=True)
exec(compile(src,str(P17/"run_codeai.py"),"exec"),globals())
