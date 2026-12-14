#!/usr/bin/env python3
"""Replay BAW R2 actual complete terminal MCP obstruction and exact one-site repair."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["baw_r2_failure"]; ci=cfg["baseline_ci"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldpath=Path("diagnostics/pz37baw/codeai-r2-yoshida-nonnegative-l2-entropy-mixing-v1/")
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
def exact_job(run,head,job,runner):
    r=read("/actions/runs/"+str(run)); j=read("/actions/jobs/"+str(job))
    assert r["head_sha"]==head and r["status"]=="completed" and r["conclusion"]=="success"
    assert j["run_id"]==run and j["runner_id"]==runner and j["status"]=="completed" and j["conclusion"]=="success"
    return j
r=read("/actions/runs/"+str(pin["run"])); j=read("/actions/jobs/"+str(pin["job"]))
assert r["head_sha"]==pin["head"] and r["status"]=="completed" and r["conclusion"]=="failure"
assert j["run_id"]==pin["run"] and j["runner_id"]==pin["runner_id"] and j["conclusion"]=="failure"
assert [(s["number"],s["name"]) for s in j["steps"] if s["conclusion"]=="failure"]==[(pin["failed_step"],pin["failed_step_name"])]
assert any(s["name"]=="Replay exact BAW R1 Lean obstruction and five-site repair" and s["conclusion"]=="success" for s in j["steps"])
log=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
assert pin["worker_id"].encode() in log and b"CODEAI_INTERNAL_OBSERVATION" in log
oldpack=(oldpath/"pack-r2.json").read_bytes()
assert blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
op=json.loads(oldpack)
assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="baw_r2_failure"}
assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
candidate=(oldpath/"candidate.lean.txt").read_bytes()
assert blob(candidate)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"] and sha(candidate)==pin["candidate_sha256"]
new=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
repaired=candidate.decode()
assert len(pin["repair_sites"])==1
for p in pin["repair_sites"]:
    assert candidate.decode().splitlines()[p["line"]-1]==p["old"].splitlines()[0]
    assert repaired.count(p["old"])==1
    repaired=repaired.replace(p["old"],p["new"],1)
assert new==repaired.encode() and blob(new)==pin["repaired_candidate_blob"]==pack["groups"][0]["candidates"][0]["blob"]
assert blob((oldpath/"run_codeai.py").read_bytes())==pin["runner_blob"]
assert blob((oldpath/"audit_r1_failure.py").read_bytes())==pin["r1_audit_blob"]
oldroot=Path("_baw_r2_history")
assert blob((oldroot/".github/workflows/lean-warm-sandbox-reusable-baw-codeai-r2-yoshida-nonnegative-l2-entropy-mixing-v1.yml").read_bytes())==pin["workflow_blob"]
assert blob((oldroot/".github/workflows/pz37baw-codeai-r2-yoshida-nonnegative-l2-entropy-mixing-v1.yml").read_bytes())==pin["outer_blob"]
with archive(pin["full"],pin["run"],pin["head"]) as f,archive(pin["compact"],pin["run"],pin["head"]) as c:
    ix=c.read("full-evidence-index.json"); assert sha(ix)==pin["index_sha256"]
    idx=json.loads(ix)
    assert len(idx)==pin["full_files"]==87 and len(c.namelist())==pin["compact_files"]==88
    assert set(f.namelist())=={r["path"] for r in idx} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in idx:
        b=f.read(r["path"]); assert r["included"] and len(b)==r["bytes"] and sha(b)==r["sha256"] and c.read(r["path"])==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"] and f.read("fixed-pack.json")==oldpack
    assert f.read("BAW/BAWR2A0/Candidate.lean")==candidate
    for n,k in (("BAW/BAWR2A0/full-source-evaluation.json","coverage_sha256"),("BAW/BAWR2A0/mcp-observation-1.json","mcp_sha256"),("BAW/BAWR2A0/receipt.json","receipt_sha256"),("internal-obstruction.json","internal_obstruction_sha256"),("summary.json","summary_sha256")):
        assert sha(f.read(n))==pin[k]
    cv=json.loads(f.read("BAW/BAWR2A0/full-source-evaluation.json"))
    rec=json.loads(f.read("BAW/BAWR2A0/receipt.json"))
    assert rec["source_head"]==pin["head"] and rec["blob"]==pin["candidate_blob"] and rec["sha256"]==pin["candidate_sha256"]
    assert rec["status"]=="MCP_OBSTRUCTION" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"]
    assert cv["complete"] and cv["terminal"] and cv["partial"] is False and cv["accounted_declarations"]==7
    assert {r["name"]:r["axioms"] for r in cv["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}==pin["protected_axioms"]
    assert all(pin["protected_axioms"].get(k)==v for k,v in cfg["baw_r1_failure"]["protected_axioms"].items())
    blocked=[r for r in cv["rows"] if r["status"]=="AXIOM_OBSTRUCTION"]
    assert len(blocked)==pin["obstructed_declarations"]==3 and all("sorryAx" in r["axioms"] for r in blocked)
    ds=cv["all_diagnostics"]
    assert len(ds)==1 and ds[0]["severity"]=="error" and ds[0]["line"]==179 and ds[0]["column"]==3 and "Type mismatch: After simplification" in ds[0]["message"] and "Tendsto.sub hpot hmean" in ds[0]["message"]
    hist=cfg["bav_parent"]["historical_receipts"]
    assert len(hist)==pin["history_count"]==72
    for n,d in {**hist,"bav-parent-replay.json":pin["parent_replay_sha256"],"baw-r1-lean-failure-replay.json":pin["r1_replay_sha256"]}.items():
        assert sha(f.read(n))==d and (out/n).read_bytes()==f.read(n)
    assert json.loads(f.read("baseline-cache-receipt.json"))["runtime"]==json.loads(os.environ["BAV_CACHE_RECEIPT"])
result={"schema":"BAW_R2_ACTUAL_LEAN_OBSTRUCTION_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":pin["runner_id"],"failed_step":pin["failed_step"],"job_log_sha256":sha(log),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"repaired_candidate_blob":blob(new),"repaired_candidate_sha256":sha(new),"full_files":len(idx),"compact_files":pin["compact_files"],"history_count":len(hist),"parent_replay_sha256":pin["parent_replay_sha256"],"r1_replay_sha256":pin["r1_replay_sha256"],"protected_axioms":pin["protected_axioms"],"errors":1,"warnings":0,"obstructed_declarations":3,"direct_called":False,"repair_sites":pin["repair_sites"],"current_candidate_lean_certified":False}
(out/"baw-r2-lean-failure-replay.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print("BAW_R2_EXACT_LEAN_OBSTRUCTION_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
