import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["bas_r1_infrastructure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldpath=Path("_bas_r1_history")/Path("diagnostics/pz37bas/codeai-r1-yoshida-volume-uniform-entropy-tensorization-v1")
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
assert j["run_id"]==pin["run"] and j["status"]=="completed" and j["conclusion"]=="failure"
assert [(s["number"],s["name"]) for s in j["steps"] if s["conclusion"]=="failure"]==[(pin["failed_step"],pin["failed_step_name"])]
for name in ("Replay exact BAR R1 infrastructure failure and bind unchanged candidate","Replay exact BAP parent and all 56 historical receipt archives","Replay exact BAQ Sandbox, independent leaf and canonical publication archives","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in j["steps"]),name
for name in ("Restore Lean once","Verify exact full cache and no-build requested imports","Evaluate full source before any CodeAI repair; MCP first and direct Lean second"):
    assert any(s["name"]==name and s["conclusion"]=="skipped" for s in j["steps"]),name
log=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
assert pin["observed_error"].encode() in log and b"CODEAI_INTERNAL_OBSERVATION {" not in log
old_workflow=(Path("_bas_r1_history")/".github/workflows/lean-warm-sandbox-reusable-bas-codeai-r1-yoshida-volume-uniform-entropy-tensorization-v1.yml").read_bytes()
assert blob(old_workflow)==pin["workflow_blob"]
with archive(pin["full"],pin["run"],pin["head"]) as f, archive(pin["compact"],pin["run"],pin["head"]) as c:
    idxraw=c.read("full-evidence-index.json"); assert sha(idxraw)==pin["index_sha256"]
    idx=json.loads(idxraw)
    assert len(idx)==pin["full_files"]==68 and len(c.namelist())==pin["compact_files"]==69
    assert set(f.namelist())=={r["path"] for r in idx} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for item in idx:
        n=item["path"]; b=f.read(n)
        assert item["included"] and len(b)==item["bytes"] and sha(b)==item["sha256"] and c.read(n)==b
        if n not in ("fixed-head.txt","fixed-pack.json"):
            assert (out/n).read_bytes()==b,n
    assert sha(f.read("fixed-head.txt"))==pin["head_sha256"] and f.read("fixed-head.txt").decode().strip()==pin["head"]
    oldpack=f.read("fixed-pack.json")
    assert oldpack==(oldpath/"pack-r1.json").read_bytes() and blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
    op=json.loads(oldpack)
    assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    expected=json.loads(json.dumps(op["codeai_repair"]))
    assert pin["missing_key"] not in expected["bar_parent"]
    expected["bar_parent"][pin["missing_key"]]=pin["correct_pack_blob"]
    assert expected=={k:v for k,v in cfg.items() if k!="bas_r1_infrastructure"}
    assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    candidate=(oldpath/"candidate.lean.txt").read_bytes()
    assert candidate==(newpath/"candidate.lean.txt").read_bytes() and blob(candidate)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"]==pack["groups"][0]["candidates"][0]["blob"]
    oldaudit=(oldpath/"audit_parent.py").read_bytes()
    newaudit=(newpath/"audit_parent.py").read_bytes()
    assert blob(oldaudit)==pin["audit_blob"] and oldaudit.count(pin["old_log_path"].encode())==1
    assert newaudit==oldaudit.replace(pin["old_log_path"].encode(),pin["new_log_path"].encode(),1)
    assert not any(n.startswith(("BAS/","GREEN/")) for n in f.namelist())
    hist=cfg["bar_parent"]["historical_receipts"]
    assert len(hist)==64 and all(sha(f.read(n))==h for n,h in hist.items())
    receipt={"schema":"BAS_R1_INFRASTRUCTURE_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"failed_step":pin["failed_step"],"classification":pin["classification"],"observed_error":pin["observed_error"],"job_log_sha256":sha(log),"full_files":len(idx),"compact_files":len(c.namelist()),"historical_receipts_rechecked":len(hist),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"correct_pack_blob":pin["correct_pack_blob"],"old_log_path":pin["old_log_path"],"new_log_path":pin["new_log_path"],"proof_observed":False,"current_candidate_lean_certified":False}
    (out/"bas-r1-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAS_R1_EXACT_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
