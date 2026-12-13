#!/usr/bin/env python3
"""Re-observe the BAR R1 infrastructure failure; assert exact one-line repair and unchanged Lean candidate."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["bar_r1_infrastructure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldpath=Path("_bar_r1_history")/Path("diagnostics/pz37bar/codeai-r1-yoshida-random-refresh-terminal-entropy-v1/")
newpath=Path(os.environ["PACK"]).parent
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

def archive(a,run,head):
    d=read("/actions/artifacts/"+str(a["id"]))
    assert not d["expired"] and d["id"]==a["id"] and d["size_in_bytes"]==a["bytes"] and d["digest"]=="sha256:"+a["digest"]
    assert d["workflow_run"]["id"]==run and d["workflow_run"]["head_sha"]==head
    raw=raw_download("/actions/artifacts/"+str(a["id"])+"/zip",a["bytes"])
    assert len(raw)==a["bytes"] and sha(raw)==a["digest"]
    z=zipfile.ZipFile(io.BytesIO(raw)); ns=z.namelist()
    assert z.testzip() is None and len(ns)==len(set(ns))
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and chr(92) not in n for n in ns)
    return z

r=read("/actions/runs/"+str(pin["run"])); j=read("/actions/jobs/"+str(pin["job"]))
assert r["head_sha"]==pin["head"] and r["status"]=="completed" and r["conclusion"]=="failure"
assert j["run_id"]==pin["run"] and j["runner_id"]==pin["runner_id"] and j["status"]=="completed" and j["conclusion"]=="failure"
assert [(s["number"],s["name"]) for s in j["steps"] if s["conclusion"]=="failure"]==[(pin["failed_step"],pin["failed_step_name"])]
for name in ("Bind pack and source pins","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in j["steps"]),name
for name in ("Replay exact BAQ R1 infrastructure failure and bind restored diagnostic root","Replay exact BAP parent and all 56 historical receipt archives","Replay exact BAQ R2 Lean failure and verify two-site repair","Replay exact BAQ R3 Lean failure and verify five-site repair","Replay exact BAQ Sandbox, independent leaf and canonical publication archives","Restore Lean once","Verify exact full cache and no-build requested imports","Evaluate full source before any CodeAI repair; MCP first and direct Lean second"):
    assert any(s["name"]==name and s["conclusion"]=="skipped" for s in j["steps"]),name
rawlog=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
assert pin["observed_error"].encode() in rawlog and b"CODEAI_INTERNAL_OBSERVATION {" not in rawlog
oldw=(Path("_bar_r1_history")/Path(".github/workflows/lean-warm-sandbox-reusable-bar-codeai-r1-yoshida-random-refresh-terminal-entropy-v1.yml")).read_bytes()
neww=Path(".github/workflows/lean-warm-sandbox-reusable-bar-codeai-r2-yoshida-random-refresh-terminal-entropy-v1.yml").read_text()
assert blob(oldw)==pin["workflow_blob"]
def extract(s):
    a=s.index("      - name: Restore immutable BAQ R2 replay root\n")
    b=s.index("      - name: Replay exact BAQ R1 infrastructure failure",a)
    return s[a:b]
oldstep=extract(oldw.decode()); newstep=extract(neww)
repair=pin["repair"]
assert oldstep.count(repair["before"])==1 and repair["added"] not in oldstep
assert newstep==oldstep.replace(repair["before"],repair["added"]+repair["before"],1)
with archive(pin["full"],pin["run"],pin["head"]) as f, archive(pin["compact"],pin["run"],pin["head"]) as c:
    idxraw=c.read("full-evidence-index.json"); assert sha(idxraw)==pin["index_sha256"]
    idx=json.loads(idxraw)
    assert len(idx)==2 and set(f.namelist())=={r["path"] for r in idx}=={"fixed-head.txt","fixed-pack.json"}
    assert len(c.namelist())==3 and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in idx:
        b=f.read(r["path"]); assert r["included"] and len(b)==r["bytes"] and sha(b)==r["sha256"] and c.read(r["path"])==b
    assert sha(f.read("fixed-head.txt"))==pin["head_sha256"] and f.read("fixed-head.txt").decode().strip()==pin["head"]
    oldpack=f.read("fixed-pack.json")
    assert oldpack==(oldpath/"pack-r1.json").read_bytes() and blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
    op=json.loads(oldpack)
    assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="bar_r1_infrastructure"}
    assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    source=(oldpath/"candidate.lean.txt").read_bytes()
    assert source==(newpath/"candidate.lean.txt").read_bytes() and blob(source)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"]==pack["groups"][0]["candidates"][0]["blob"]
    pa=(oldpath/"audit_parent.py").read_bytes()
    assert pa==(newpath/"audit_parent.py").read_bytes() and blob(pa)==pin["parent_audit_blob"]
    receipt={"schema":"BAR_R1_INFRASTRUCTURE_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":pin["runner_id"],"failed_step":pin["failed_step"],"classification":pin["classification"],"observed_error":pin["observed_error"],"job_log_sha256":sha(rawlog),"full_files":len(idx),"compact_files":len(c.namelist()),"candidate_blob":blob(source),"candidate_sha256":sha(source),"parent_audit_unchanged":True,"proof_observed":False,"current_candidate_lean_certified":False}
    (out/"bar-r1-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAR_R1_EXACT_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
