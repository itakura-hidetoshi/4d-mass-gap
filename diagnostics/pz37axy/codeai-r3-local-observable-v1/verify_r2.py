#!/usr/bin/env python3
"""Bind the R2 pre-Lean infrastructure failure to the exact R3 adapter repair."""
import base64,hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
pack=json.loads(Path(os.environ["PACK"]).read_text())
p=pack["prior_infrastructure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
def get(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
def gitblob(expected):
    item=get("/git/blobs/"+expected)
    assert item["sha"]==expected and item["encoding"]=="base64"
    raw=base64.b64decode(item["content"])
    assert blob(raw)==expected and len(raw)==item["size"]
    return raw
run=get("/actions/runs/"+str(p["run"]))
assert run["id"]==p["run"] and run["head_sha"]==p["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=next(j for j in get("/actions/runs/"+str(p["run"])+"/jobs")["jobs"] if j["id"]==p["job"])
assert job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert steps["Bind pack and source pins"]=="failure"
assert steps["Reobserve exact R1 terminal full-source evidence and typed repair"]=="skipped"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="skipped"
assert steps["Preserve all candidate and cache evidence"]=="success"
art=get("/actions/artifacts/"+str(p["artifact"]))
assert art["id"]==p["artifact"] and art["workflow_run"]["id"]==p["run"] and art["workflow_run"]["head_sha"]==p["head"]
assert not art["expired"] and art["size_in_bytes"]==p["zip_bytes"] and art["digest"]=="sha256:"+p["zip_sha256"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
req=urllib.request.Request(root+"/actions/artifacts/"+str(p["artifact"])+"/zip",headers=headers)
try:
    urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://") and 0<p["zip_bytes"]<=10000000
with urllib.request.urlopen(location,timeout=60) as r:
    raw=r.read(p["zip_bytes"]+1)
assert len(raw)==p["zip_bytes"] and sha(raw)==p["zip_sha256"]
(out/"prior-r2.zip").write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and set(z.namelist())=={"fixed-head.txt","fixed-pack.json"} and len(z.namelist())==p["entries"]
    assert z.read("fixed-head.txt").decode().strip()==p["head"]
    prior=z.read("fixed-pack.json")
    assert blob(prior)==p["pack_blob"] and sha(prior)==p["pack_sha256"]
oldpack=json.loads(prior)
current=json.loads(json.dumps(pack))
del current["prior_infrastructure"]
current["groups"][0]["candidates"][0]=oldpack["groups"][0]["candidates"][0]
assert current==oldpack
entry=pack["groups"][0]["candidates"][0]
source=Path(entry["path"]).read_bytes()
assert source==gitblob(p["source_blob"]) and blob(source)==entry["blob"]==p["source_blob"] and sha(source)==p["source_sha256"]
old_adapter=gitblob(p["adapter_blob"])
old=old_adapter.decode()
assert old.count(p["bad_anchor"])==p["fixed_anchor_count"]==2
fixed=old.replace(p["bad_anchor"],p["fixed_anchor"]).replace("AXYNativeR2","AXYNativeR3").replace("AXYR2","AXYR3").replace("AXY_R2","AXY_R3")
anchor='    protected.update(prior["protected_axioms"])\n'
assert fixed.count(anchor)==1
fixed=fixed.replace(anchor,anchor+'    infra=json.loads((output/"prior-r2-infrastructure.json").read_text())\n    require(infra["status"]=="SUCCESS" and infra["source_blob"]==warm.blob(seed) and infra["source_sha256"]==sha(seed),"R2 infrastructure binding")\n')
adapter=Path(entry["path"]).with_name("run_codeai.py").read_bytes()
assert adapter==fixed.encode()
compile(fixed,"R3-adapter","exec")
(out/"prior-r2-adapter.py.txt").write_bytes(old_adapter)
receipt={"status":"SUCCESS","prior_run":p["run"],"prior_job":p["job"],"prior_artifact":p["artifact"],"prior_zip_sha256":sha(raw),"prior_adapter_blob":blob(old_adapter),"new_adapter_blob":blob(adapter),"source_blob":blob(source),"source_sha256":sha(source),"mathematical_source_changed":False,"prior_lean_evaluation":"NOT_EXECUTED","restored_fixed_anchor_count":2}
(out/"prior-r2-infrastructure.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AXY_R2_INFRASTRUCTURE_REPAIR_BINDING_SUCCESS: unchanged Lean source, exact R2 pack and adapter, restored fixed R14 anchors",flush=True)
