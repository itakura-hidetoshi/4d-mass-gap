#!/usr/bin/env python3
"""Re-observe exact BAQ R3 failure and bind R4 five-site source repair."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["baq_r3_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldpath=Path("diagnostics/pz37baq/codeai-r3-yoshida-random-refresh-path-entropy-v1/")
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
assert job["run_id"]==pin["run"] and isinstance(job["runner_id"],int) and job["runner_id"]>0 and job["status"]=="completed" and job["conclusion"]=="failure"
assert [(s["number"],s["name"]) for s in job["steps"] if s["conclusion"]=="failure"]==[(pin["failed_step"],pin["failed_step_name"])]
for name in ("Replay exact BAQ R1 infrastructure failure and bind restored diagnostic root","Replay exact BAP parent and all 56 historical receipt archives","Verify exact full cache and no-build requested imports","Check exact restored BAP independently certified module","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in job["steps"]),name
rawlog=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
assert b"CODEAI_INTERNAL_OBSERVATION" in rawlog
with archive(pin["full"]) as f,archive(pin["compact"]) as c:
    idxraw=c.read("full-evidence-index.json"); assert sha(idxraw)==pin["index_sha256"]
    idx=json.loads(idxraw)
    assert len(idx)==74 and set(f.namelist())=={r["path"] for r in idx}
    assert len(c.namelist())==75 and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in idx:
        b=f.read(r["path"]); assert r["included"] and len(b)==r["bytes"] and sha(b)==r["sha256"] and c.read(r["path"])==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    oldpack=f.read("fixed-pack.json")
    assert oldpack==(oldpath/"pack-r3.json").read_bytes() and blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
    op=json.loads(oldpack)
    assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="baq_r3_failure"}
    assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    prefix="BAQ/BAQR3A0/"
    source=f.read(prefix+"Candidate.lean")
    assert source==(oldpath/"candidate.lean.txt").read_bytes() and blob(source)==pin["candidate_blob"] and sha(source)==pin["candidate_sha256"]
    assert op["groups"][0]["candidates"][0]["blob"]==pin["candidate_blob"]
    edits=[["    rw [Function.iterate_succ_apply']\n    change w*(∑ e ∈ S, Path beta S n (Total beta S A) (R beta {e} g)) ≤\n      (q S)^(n+1)*Total beta S A g","    have hs : Path beta S (n+1) (Total beta S A) g =\n        w*(∑ e ∈ S, Path beta S n (Total beta S A) (R beta {e} g)) :=\n      congrFun (Function.iterate_succ_apply' (Step beta S) n (Total beta S A)) g\n    rw [hs]"],[" := by\n      rw [Function.iterate_succ_apply']"," :=\n      congrFun (Function.iterate_succ_apply' (Step beta S) n (H beta S A)) g"],[" := by\n      rw [Function.iterate_succ_apply']"," :=\n      congrFun (Function.iterate_succ_apply' (Step beta S) (n+1) (H beta S A)) g"],[" := by\n      rw [Function.iterate_succ_apply']"," :=\n      congrFun (Function.iterate_succ_apply' (Step beta S) n (Total beta S A)) g"],["    field_simp [hn.ne'] <;> ring","    field_simp [hn.ne']\n    ring"]]
    repaired=source
    for (before,after),count in zip(edits,(1,3,2,1,1),strict=True):
        before=before.encode(); after=after.encode()
        assert repaired.count(before)==count
        repaired=repaired.replace(before,after,1)
    assert repaired==(newpath/"candidate.lean.txt").read_bytes()
    assert blob(repaired)==pin["new_candidate_blob"]==pack["groups"][0]["candidates"][0]["blob"] and sha(repaired)==pin["new_candidate_sha256"]
    for name,h in (("full-source-evaluation.json",pin["coverage_sha256"]),("mcp-observation-1.json",pin["observation_sha256"]),("receipt.json",pin["receipt_sha256"])):
        assert sha(f.read(prefix+name))==h
    cov=json.loads(f.read(prefix+"full-source-evaluation.json"))
    assert cov["terminal"] and cov["accounted_declarations"]==6 and cov["source_lines"]==188 and cov["source_sha256"]==pin["candidate_sha256"]
    ds=cov["all_diagnostics"]
    assert sorted((d["line"],d["severity"]) for d in ds)==[(91,"error"),(124,"error"),(127,"error"),(130,"error"),(164,"warning")]
    assert all("Did not find an occurrence of the pattern" in d["message"] for d in ds if d["severity"]=="error")
    assert any("unnecessarySeqFocus" in d["message"] for d in ds if d["severity"]=="warning")
    rows={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert rows==pin["required_axioms"]
    assert all("sorryAx" in r["axioms"] for r in cov["rows"] if r["name"] not in rows)
    rec=json.loads(f.read(prefix+"receipt.json"))
    assert rec["direct_called"] is False and rec["failure_stage"]=="real_lean_mcp"
    assert sha(f.read("baq-r1-infrastructure-replay.json"))==pin["r1_replay_sha256"]
    assert (out/"baq-r1-infrastructure-replay.json").read_bytes()==f.read("baq-r1-infrastructure-replay.json")
    assert sha(f.read("baq-r2-failure-replay.json"))==pin["r2_replay_sha256"]
    assert (out/"baq-r2-failure-replay.json").read_bytes()==f.read("baq-r2-failure-replay.json")
    for name,h in cfg["bap_parent"]["historical_receipts"].items():
        assert sha(f.read(name))==h and (out/name).read_bytes()==f.read(name)
    result={"head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":job["runner_id"],"full_files":len(idx),"compact_files":len(c.namelist()),"job_log_sha256":sha(rawlog),"old_candidate_blob":pin["candidate_blob"],"new_candidate_blob":blob(repaired),"new_candidate_sha256":sha(repaired),"required_axioms":rows,"errors":4,"warnings":1,"r1_replay_exact":True,"historical_receipts_exact":True,"r2_replay_exact":True,"five_site_repair_exact":True,"current_candidate_lean_certified":False}
    (out/"baq-r3-failure-replay.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print("BAQ_R3_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
