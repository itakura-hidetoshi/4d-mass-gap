#!/usr/bin/env python3
"""Reobserve the exact R2 infrastructure failure; no proof observation or promotion."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]; pin=cfg["bap_r2_infrastructure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r: return json.load(r)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def raw_download(path,limit):
    req=urllib.request.Request(root+path,headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
        raise AssertionError("expected download redirect")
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
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and "\\" not in n for n in ns)
    return z
run=read("/actions/runs/"+str(pin["run"])); job=read("/actions/jobs/"+str(pin["job"]))
assert run["head_sha"]==pin["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["runner_id"]==pin["runner_id"] and job["status"]=="completed" and job["conclusion"]=="failure"
assert [(s["number"],s["name"]) for s in job["steps"] if s["conclusion"]=="failure"]==[(pin["failed_step"],pin["failed_step_name"])]
for name in ("Replay exact BAO parent and all 52 historical receipt archives","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in job["steps"]),name
for name in ("Restore Lean once","Restore mathlib once","Restore exact certified full project","Verify exact full cache and no-build requested imports","Evaluate full source before any CodeAI repair; MCP first and direct Lean second"):
    assert any(s["name"]==name and s["conclusion"]=="skipped" for s in job["steps"]),name
rawlog=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
log=rawlog.decode("utf-8")
assert pin["observed_error"] in log and "CODEAI_INTERNAL_OBSERVATION {" not in log
oldpath=Path("_bap_r2_history")/Path("diagnostics/pz37bap/codeai-r2-yoshida-random-scan-entropy-convexity-v1/")
newpath=Path(os.environ["PACK"]).parent
old_script=(oldpath/"audit_r1_failure.py").read_bytes()
assert blob(old_script)==pin["original_r1_audit_blob"]
corrected=old_script.decode()
for a,b in pin["filename_repairs"]:
    assert corrected.count(a)==1
    corrected=corrected.replace(a,b)
a='if k!="bap_r1_failure"'; b='if k not in ("bap_r1_failure","bap_r2_infrastructure")'
assert corrected.count(a)==1
corrected=corrected.replace(a,b).encode()
assert corrected==(newpath/"audit_r1_failure.py").read_bytes() and blob(corrected)==pin["corrected_r1_audit_blob"]
assert (oldpath/"audit_parent.py").read_bytes()==(newpath/"audit_parent.py").read_bytes()
with archive(pin["full"]) as f,archive(pin["compact"]) as c:
    index=c.read("full-evidence-index.json"); assert sha(index)==pin["index_sha256"]
    idx=json.loads(index)
    assert len(idx)==len({r["path"] for r in idx})==57 and set(f.namelist())=={r["path"] for r in idx}
    assert len(c.namelist())==58 and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in idx:
        b=f.read(r["path"])
        assert r["included"] and len(b)==r["bytes"] and sha(b)==r["sha256"] and c.read(r["path"])==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    oldpack=f.read("fixed-pack.json")
    assert oldpack==(oldpath/"pack-r2.json").read_bytes() and blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
    op=json.loads(oldpack)
    assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="bap_r2_infrastructure"}
    assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    candidate=(oldpath/"candidate.lean.txt").read_bytes()
    assert candidate==(newpath/"candidate.lean.txt").read_bytes() and blob(candidate)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"]==pack["groups"][0]["candidates"][0]["blob"]
    hist=cfg["bao_parent"]["historical_receipts"]; assert len(hist)==52
    for name,digest in hist.items():
        assert sha(f.read(name))==digest
    assert len(pin["file_digests"])==3
    for name,digest in pin["file_digests"].items():
        assert sha(f.read(name))==digest
    names=set(hist)|set(pin["file_digests"])
    assert len(names)==55 and set(f.namelist())==names|{"fixed-head.txt","fixed-pack.json"}
    assert all((out/n).read_bytes()==f.read(n) for n in names)
    assert not any(n.startswith("BAP/") or n.startswith("GREEN/") for n in f.namelist())
    assert "summary.json" not in f.namelist() and "internal-obstruction.json" not in f.namelist()
    assert all(not (out/a).exists() and (out/b).is_file() for a,b in pin["filename_repairs"])
    r1=json.loads((out/"bap-r1-failure-replay.json").read_text())
    assert r1["complete_terminal_real_mcp"] and r1["errors"]==20 and r1["warnings"]==1 and r1["historical_receipts_rechecked"]==52 and r1["repaired_sha256"]==sha(candidate) and r1["repaired_blob"]==blob(candidate)
    receipt={"schema":"BAP_R2_INFRASTRUCTURE_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":pin["runner_id"],"failed_step":pin["failed_step"],"classification":pin["classification"],"observed_error":pin["observed_error"],"job_log_sha256":sha(rawlog),"full_files":len(idx),"compact_files":len(c.namelist()),"unchanged_replayed_files":len(names),"historical_receipts_rechecked":len(hist),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"original_r1_audit_blob":blob(old_script),"corrected_r1_audit_blob":blob(corrected),"filename_repairs":pin["filename_repairs"],"corrected_r1_replay_success":True,"proof_observed":False,"current_candidate_lean_certified":False}
    (out/"bap-r2-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAP_R2_EXACT_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
