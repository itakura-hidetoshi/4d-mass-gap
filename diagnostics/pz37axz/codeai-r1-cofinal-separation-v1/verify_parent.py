#!/usr/bin/env python3
"""Require the exact canonical Fast Check recovery, and retain the failed relay and independent audit."""
import hashlib,io,json,os,re,sys,time,urllib.error,urllib.request,zipfile
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
pack=json.loads(Path(os.environ["PACK"]).read_text())
p=pack["codeai_repair"]["baseline_ci"]
assert p["head_sha"]==pack["baseline_commit"]
def get(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
def require_run():
    run=get("/actions/runs/"+str(p["run_id"]))
    assert run["id"]==p["run_id"] and run["head_sha"]==p["head_sha"] and run["event"]=="push" and run["name"]=="PR Lean Fast Check"
    return run
def gate():
    for _ in range(120):
        run=require_run()
        if run["status"]=="completed": break
        time.sleep(10)
    else: raise RuntimeError("HOLD: exact canonical recovery has not reached terminal state")
    jobs=get("/actions/runs/"+str(p["run_id"])+"/jobs")["jobs"]
    fallback=next(j for j in jobs if j["id"]==p["job_id"])
    relay=next(j for j in jobs if j["id"]==p["relay_job"])
    assert relay["name"]=="Relay independently certified Lean leaf outputs" and relay["conclusion"]=="failure"
    rs={s["name"]:s["conclusion"] for s in relay["steps"]}
    assert rs["Verify delta and no-build imports without re-elaboration"]=="failure" and rs["Archive relay receipt"]=="success"
    assert fallback["name"]=="Changed Lean fast check" and fallback["status"]=="completed" and fallback["conclusion"]=="success"
    fs={s["name"]:s["conclusion"] for s in fallback["steps"]}
    for name in ("Run changed Lean fast check","Upload Lean fast-check diagnostics","Check Lake cache is saveable"):
        assert fs[name]=="success",name
    assert fs["Save MGAP4D project olean cache from trusted branches"] in ("success","skipped")
    status=get("/commits/"+p["head_sha"]+"/status")["statuses"]
    assert any(x["context"]=="chatgpt-ci-receipt/PR Lean Fast Check" and x["state"]=="success" and x["target_url"].endswith("/"+str(p["run_id"])) for x in status)
    artifacts=get("/actions/runs/"+str(p["run_id"])+"/artifacts")["artifacts"]
    matches=[x for x in artifacts if x["name"]=="lean-fast-check-log" and not x["expired"]]
    assert len(matches)==1
    a=matches[0]
    assert a["workflow_run"]["id"]==p["run_id"] and a["workflow_run"]["head_sha"]==p["head_sha"] and re.fullmatch(r"sha256:[0-9a-f]{64}",a["digest"])
    return {"run_id":p["run_id"],"job_id":p["job_id"],"head_sha":p["head_sha"],"conclusion":"success","publication":"canonical_fast_check_fallback","overall_run_conclusion":run["conclusion"],"relay_conclusion":"failure","cache_save":fs["Save MGAP4D project olean cache from trusted branches"],"log_artifact":a["id"],"log_bytes":a["size_in_bytes"],"log_digest":a["digest"]}
def download(id,size,digest,run,head):
    a=get("/actions/artifacts/"+str(id))
    assert a["id"]==id and not a["expired"] and a["size_in_bytes"]==size and a["digest"]==digest
    assert a["workflow_run"]["id"]==run and a["workflow_run"]["head_sha"]==head
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,req,fp,code,msg,headers,newurl): return None
    req=urllib.request.Request(root+"/actions/artifacts/"+str(id)+"/zip",headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
        raise RuntimeError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://") and 0<size<=50000000
    with urllib.request.urlopen(location,timeout=90) as r:
        raw=r.read(size+1)
    assert len(raw)==size and "sha256:"+sha(raw)==digest
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        assert z.testzip() is None and len(set(z.namelist()))==len(z.namelist())
    return raw
receipt=gate()
if "--select" in sys.argv:
    with open(os.environ["GITHUB_OUTPUT"],"a") as out:
        out.write("cache_receipt="+json.dumps(receipt,separators=(",",":"))+"\n")
    print("AXY_CANONICAL_FALLBACK_GATE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
    sys.exit(0)
assert json.loads(os.environ["AXY_CACHE_RECEIPT"])==receipt,"select receipt differs"
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence";out.mkdir(parents=True,exist_ok=True)
ind=download(p["independent_artifact"],p["independent_bytes"],p["independent_digest"],p["independent_run"],p["formal_head"])
relay=download(p["relay_artifact"],p["relay_bytes"],p["relay_digest"],p["run_id"],p["head_sha"])
logzip=download(receipt["log_artifact"],receipt["log_bytes"],receipt["log_digest"],p["run_id"],p["head_sha"])
(out/"parent-independent.zip").write_bytes(ind)
(out/"parent-failed-relay.zip").write_bytes(relay)
(out/"parent-fallback-log.zip").write_bytes(logzip)
with zipfile.ZipFile(io.BytesIO(ind)) as z:
    raw=z.read("receipt.json")
    assert sha(raw)==p["independent_receipt_sha256"]
    r=json.loads(raw)
    assert r["run_id"]==p["independent_run"] and r["pr"]==p["pr"] and r["base"]==p["predecessor"] and r["head"]==p["formal_head"] and r["test_merge"]==p["test_merge"] and r["binding"]["tree"]==pack["codeai_repair"]["baseline_tree"]
    assert r["audit"]==p["parent_audit"] and len(r["files"])==8
    for f in r["files"]:
        data=z.read("delta/"+f["path"]); assert len(data)==f["size"] and sha(data)==f["sha256"]
    olean=next(f for f in r["files"] if f["path"].endswith("PZ37AXY.olean"))
    assert olean["size"]==p["independent_olean_bytes"] and olean["sha256"]==p["independent_olean_sha256"]
with zipfile.ZipFile(io.BytesIO(relay)) as z:
    assert z.namelist()==["verified-receipt.json"]
    v=json.loads(z.read("verified-receipt.json"))
    assert v["merged_commit"]==p["head_sha"] and v["artifact_id"]==p["independent_artifact"] and v["artifact_digest"]==p["independent_digest"] and v["independent_job_id"]==p["independent_job"]
    assert all(v[k]==r[k] for k in ("audit","base","binding","files","head","leaves","pr","run_id","test_merge"))
with zipfile.ZipFile(io.BytesIO(logzip)) as z:
    assert z.namelist()==["lean-fast.log"]
    raw=z.read("lean-fast.log")
log=raw.decode()
assert "Build completed successfully" in log
maps={}
for name,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
    if name not in p["parent_audit"]: continue
    value=sorted({x.strip() for x in ax.split(",") if x.strip()})
    assert name not in maps or maps[name]==value
    maps[name]=value
assert maps==p["parent_audit"]
assert not re.search(r"(?m)^(?:error|warning): .*PZ37AXY\.lean:",log)
module=pack["imports"][0].replace(".","/")
source=Path(module+".lean").read_bytes()
assert sha(source)==p["parent_source_sha256"]
data=Path(".lake/build/lib/lean/"+module+".olean").read_bytes()
result={"status":"SUCCESS","head_sha":p["head_sha"],"publication":p["publication"],"audit":maps,"independent_olean_sha256":p["independent_olean_sha256"],"independent_olean_bytes":p["independent_olean_bytes"],"restored_olean_sha256":sha(data),"restored_olean_bytes":len(data),"byte_equal":sha(data)==p["independent_olean_sha256"],"relay_failure_preserved":True,"fallback_log_sha256":sha(raw),"fallback_log_artifact":receipt["log_artifact"],"independent_files_verified":8,"restored_import_mcp_required":True}
(out/"parent-fallback-audit.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print("AXY_FALLBACK_EVIDENCE_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
