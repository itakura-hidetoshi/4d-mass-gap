#!/usr/bin/env python3
"""Replay actual BAU R2 transport failure, exact partial archives and unchanged candidate."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack_path=Path(os.environ["PACK"]); pack=json.loads(pack_path.read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["bau_r2_transport"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldroot=Path("_bau_r2_history"); oldpath=oldroot/"diagnostics/pz37bau/codeai-r2-yoshida-volume-uniform-l2-mlsi-v1"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def raw_download(path,limit):
    try:
        urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+path,headers=headers),timeout=30)
        raise AssertionError("expected redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as r: raw=r.read(limit+1)
    assert len(raw)<=limit
    return raw
def archive(a):
    d=read("/actions/artifacts/"+str(a["id"]))
    assert not d["expired"] and d["id"]==a["id"] and d["size_in_bytes"]==a["bytes"] and d["digest"]=="sha256:"+a["digest"]
    assert d["workflow_run"]["id"]==pin["run"] and d["workflow_run"]["head_sha"]==pin["head"]
    raw=raw_download("/actions/artifacts/"+str(a["id"])+"/zip",a["bytes"])
    assert len(raw)==a["bytes"] and sha(raw)==a["digest"]
    z=zipfile.ZipFile(io.BytesIO(raw)); ns=z.namelist()
    assert z.testzip() is None and len(ns)==len(set(ns))
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and chr(92) not in n for n in ns)
    return z
r=read("/actions/runs/"+str(pin["run"])); j=read("/actions/jobs/"+str(pin["job"]))
assert r["head_sha"]==pin["head"] and r["status"]=="completed" and r["conclusion"]=="failure"
assert j["run_id"]==pin["run"] and j["runner_id"]==pin["runner_id"] and j["conclusion"]=="failure"
assert [(s["number"],s["name"]) for s in j["steps"] if s["conclusion"]=="failure"]==[(pin["failed_step"],pin["failed_step_name"])]
assert any(s["name"]=="Evaluate full source before any CodeAI repair; MCP first and direct Lean second" and s["conclusion"]=="skipped" for s in j["steps"])
log=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
assert pin["observed_error"].encode() in log and pin["worker_id"].encode() in log
assert b'audit_parent.py", line 40' in log and b"CODEAI_INTERNAL_OBSERVATION" not in log
oldpack=(oldpath/"pack-r2.json").read_bytes()
assert blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
op=json.loads(oldpack)
assert all(op[key]==pack[key] for key in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k not in ("bau_r2_transport","transport_retry")}
assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
candidate=(oldpath/"candidate.lean.txt").read_bytes()
assert candidate==(pack_path.parent/"candidate.lean.txt").read_bytes()
assert blob(candidate)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"]==pack["groups"][0]["candidates"][0]["blob"]
for name,key in (("run_codeai.py","evaluator_blob"),("audit_parent.py","parent_audit_blob"),("audit_r1_infrastructure.py","r1_audit_blob")):
    assert blob((oldpath/name).read_bytes())==pin[key]
assert blob((oldroot/".github/workflows/lean-warm-sandbox-reusable-bau-codeai-r2-yoshida-volume-uniform-l2-mlsi-v1.yml").read_bytes())==pin["workflow_blob"]
assert blob((oldroot/".github/workflows/pz37bau-codeai-r2-yoshida-volume-uniform-l2-mlsi-v1.yml").read_bytes())==pin["outer_blob"]
assert (oldpath/"audit_parent.py").read_bytes()==(pack_path.parent/"audit_parent.py").read_bytes()
with archive(pin["full"]) as f,archive(pin["compact"]) as c:
    idxraw=c.read("full-evidence-index.json")
    assert sha(idxraw)==pin["index_sha256"]
    idx=json.loads(idxraw)
    assert len(idx)==pin["full_files"]==4 and len(c.namelist())==pin["compact_files"]==5
    assert set(f.namelist())=={x["path"] for x in idx} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for item in idx:
        n=item["path"]; b=f.read(n)
        assert item["included"] and len(b)==item["bytes"] and sha(b)==item["sha256"] and c.read(n)==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"] and f.read("fixed-pack.json")==oldpack
    assert set(f.namelist())==set(pin["prior_receipts"])|{"fixed-head.txt","fixed-pack.json"}
    for n,d in pin["prior_receipts"].items():
        assert sha(f.read(n))==d and (out/n).read_bytes()==f.read(n)
receipt={"schema":"BAU_R2_TRANSPORT_FAILURE_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":pin["runner_id"],"worker_id":pin["worker_id"],"failed_step":pin["failed_step"],"classification":pin["classification"],"observed_error":pin["observed_error"],"job_log_sha256":sha(log),"proof_observed":False,"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"full_files":len(idx),"compact_files":pin["compact_files"],"prior_receipts_rechecked":len(pin["prior_receipts"]),"current_candidate_lean_certified":False}
(out/"bau-r2-transport-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("BAU_R2_EXACT_TRANSPORT_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
