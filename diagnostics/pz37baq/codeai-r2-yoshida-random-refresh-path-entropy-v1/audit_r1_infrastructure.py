#!/usr/bin/env python3
"""Exact BAQ R1 pre-proof missing-parent-directory failure and restored-root audit."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]; pin=cfg["baq_r1_infrastructure"]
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
for name in ("Bind pack and source pins","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in job["steps"]),name
for name in ("Replay exact BAP parent and all 56 historical receipt archives","Restore Lean once","Restore mathlib once","Restore exact certified full project","Verify exact full cache and no-build requested imports","Evaluate full source before any CodeAI repair; MCP first and direct Lean second"):
    assert any(s["name"]==name and s["conclusion"]=="skipped" for s in job["steps"]),name
rawlog=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
log=rawlog.decode("utf-8")
assert pin["observed_error"] in log and "CODEAI_INTERNAL_OBSERVATION {" not in log
oldpath=Path("_baq_r1_history")/Path("diagnostics/pz37baq/codeai-r1-yoshida-random-refresh-path-entropy-v1/")
newpath=Path(os.environ["PACK"]).parent
oldw=Path("_baq_r1_history")/Path(".github/workflows/lean-warm-sandbox-reusable-baq-codeai-r1-yoshida-random-refresh-path-entropy-v1.yml")
neww=Path(".github/workflows/lean-warm-sandbox-reusable-baq-codeai-r2-yoshida-random-refresh-path-entropy-v1.yml")
raw=oldw.read_bytes(); assert blob(raw)==pin["old_workflow_blob"]
oldtext=raw.decode(); newtext=neww.read_text()
a=oldtext.index("      - name: Restore exact R3 diagnostic root")
b=oldtext.index("      - uses: actions/checkout@v6",a)
c=newtext.index("      - name: Restore exact R3 diagnostic root")
d=newtext.index("      - uses: actions/checkout@v6",c)
oldstep=oldtext[a:b]; newstep=newtext[c:d]; repair=pin["repair"]
assert oldstep.count(repair["before"])==1 and repair["added"] not in oldstep
assert newstep==oldstep.replace(repair["before"],repair["added"]+repair["before"])
assert blob((oldpath/"audit_parent.py").read_bytes())==pin["parent_audit_blob"] and (oldpath/"audit_parent.py").read_bytes()==(newpath/"audit_parent.py").read_bytes()
restored=Path("diagnostics/pz37bap/codeai-r3-yoshida-random-scan-entropy-convexity-v1")
assert blob((restored/"pack-r3.json").read_bytes())==pin["restored_pack_blob"]
assert blob((restored/"candidate.lean.txt").read_bytes())==pin["restored_source_blob"]
assert (restored/"pack-r3.json").read_bytes()==(Path("_bap_r3_history")/restored/"pack-r3.json").read_bytes()
assert (restored/"candidate.lean.txt").read_bytes()==(Path("_bap_r3_history")/restored/"candidate.lean.txt").read_bytes()
with archive(pin["full"]) as f,archive(pin["compact"]) as c:
    index=c.read("full-evidence-index.json"); assert sha(index)==pin["index_sha256"]
    idx=json.loads(index)
    assert len(idx)==2 and set(f.namelist())=={r["path"] for r in idx}=={"fixed-head.txt","fixed-pack.json"}
    assert len(c.namelist())==3 and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in idx:
        b=f.read(r["path"])
        assert r["included"] and len(b)==r["bytes"] and sha(b)==r["sha256"] and c.read(r["path"])==b
    assert sha(f.read("fixed-head.txt"))==pin["head_sha256"] and f.read("fixed-head.txt").decode().strip()==pin["head"]
    oldpack=f.read("fixed-pack.json")
    assert oldpack==(oldpath/"pack-r1.json").read_bytes() and blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
    op=json.loads(oldpack)
    assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="baq_r1_infrastructure"}
    assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    candidate=(oldpath/"candidate.lean.txt").read_bytes()
    assert candidate==(newpath/"candidate.lean.txt").read_bytes() and blob(candidate)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"]==pack["groups"][0]["candidates"][0]["blob"]
    receipt={"schema":"BAQ_R1_INFRASTRUCTURE_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":pin["runner_id"],"failed_step":pin["failed_step"],"classification":pin["classification"],"observed_error":pin["observed_error"],"job_log_sha256":sha(rawlog),"full_files":len(idx),"compact_files":len(c.namelist()),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"restored_pack_blob":pin["restored_pack_blob"],"restored_source_blob":pin["restored_source_blob"],"parent_audit_unchanged":True,"proof_observed":False,"current_candidate_lean_certified":False}
    (out/"baq-r1-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAQ_R1_EXACT_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
