#!/usr/bin/env python3
"""Replay R3 actual Lean obstruction, complete archives, protected axioms and exact source repair."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack_path=Path(os.environ["PACK"]); pack=json.loads(pack_path.read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["bau_r3_lean_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldroot=Path("_bau_r3_history"); oldpath=oldroot/"diagnostics/pz37bau/codeai-r3-yoshida-volume-uniform-l2-mlsi-v1"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r: return json.load(r)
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
for name in ("Replay exact BAU R1 infrastructure failure and unchanged candidate","Replay exact BAU R2 transport failure and partial archives","Replay exact BAT Sandbox, independent leaf and canonical publication archives","Verify exact full cache and no-build requested imports"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in j["steps"])
log=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
assert pin["worker_id"].encode() in log and b"BAU_TRANSPORT_RETRY_SELF_TEST_SUCCESS" in log
assert b"CODEAI_INTERNAL_OBSERVATION" in log and b"Finset.sum_coe_sort S" in log
oldpack=(oldpath/"pack-r3.json").read_bytes()
assert blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
op=json.loads(oldpack)
assert all(op[key]==pack[key] for key in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="bau_r3_lean_failure"}
assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
candidate=(oldpath/"candidate.lean.txt").read_bytes()
assert blob(candidate)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"] and sha(candidate)==pin["candidate_sha256"]
assert candidate.decode().splitlines()[pin["repair"]["line"]-1]==pin["repair"]["old"]
assert candidate.decode().count(pin["repair"]["old"])==1
repaired=(pack_path.parent/"candidate.lean.txt").read_bytes()
assert repaired==candidate.decode().replace(pin["repair"]["old"],pin["repair"]["new"],1).encode()
assert blob(repaired)==pin["repaired_candidate_blob"]==pack["groups"][0]["candidates"][0]["blob"]
assert cfg["bau_clipping_api"][pin["repair"]["mathlib_path"]]==pin["repair"]["mathlib_blob"]
for name,key in (("run_codeai.py","evaluator_blob"),("audit_parent.py","parent_audit_blob"),("audit_r2_transport.py","r2_audit_blob"),("retry_read.py","retry_blob")):
    assert blob((oldpath/name).read_bytes())==pin[key]
for name in ("audit_parent.py","retry_read.py"):
    assert (oldpath/name).read_bytes()==(pack_path.parent/name).read_bytes()
assert blob((oldroot/".github/workflows/lean-warm-sandbox-reusable-bau-codeai-r3-yoshida-volume-uniform-l2-mlsi-v1.yml").read_bytes())==pin["workflow_blob"]
assert blob((oldroot/".github/workflows/pz37bau-codeai-r3-yoshida-volume-uniform-l2-mlsi-v1.yml").read_bytes())==pin["outer_blob"]
with archive(pin["full"]) as f,archive(pin["compact"]) as c:
    idxraw=c.read("full-evidence-index.json"); assert sha(idxraw)==pin["index_sha256"]
    idx=json.loads(idxraw)
    assert len(idx)==pin["full_files"]==83 and len(c.namelist())==pin["compact_files"]==84
    assert set(f.namelist())=={x["path"] for x in idx} and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for item in idx:
        n=item["path"]; b=f.read(n)
        assert item["included"] and len(b)==item["bytes"] and sha(b)==item["sha256"] and c.read(n)==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"] and f.read("fixed-pack.json")==oldpack
    assert f.read("BAU/BAUR3A0/Candidate.lean")==candidate
    for n,k in (("BAU/BAUR3A0/receipt.json","receipt_sha256"),("BAU/BAUR3A0/full-source-evaluation.json","coverage_sha256"),("BAU/BAUR3A0/mcp-observation-1.json","mcp_sha256"),("internal-obstruction.json","obstruction_sha256"),("summary.json","summary_sha256")):
        assert sha(f.read(n))==pin[k]
    rec=json.loads(f.read("BAU/BAUR3A0/receipt.json")); cv=rec["full_source_evaluation"]
    assert rec["source_head"]==pin["head"] and rec["blob"]==pin["candidate_blob"] and rec["sha256"]==pin["candidate_sha256"]
    assert rec["status"]=="MCP_OBSTRUCTION" and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"]
    assert cv["complete"] and cv["terminal"] and cv["accounted_declarations"]==7 and len(cv["all_diagnostics"])==1
    diag=cv["all_diagnostics"][0]
    assert diag["line"]==133 and diag["severity"]=="error" and "Type mismatch" in diag["message"] and "Finset.sum_coe_sort S" in diag["message"]
    assert {x["name"]:x["axioms"] for x in cv["rows"] if x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}==pin["protected_axioms"]
    bad=[x for x in cv["rows"] if x["status"]=="AXIOM_OBSTRUCTION"]
    assert len(bad)==4 and all(set(x["axioms"])=={"Classical.choice","Quot.sound","propext","sorryAx"} for x in bad)
    assert json.loads(f.read("summary.json"))["winners"]=={} and "GREEN/receipt.json" not in f.namelist()
    hist=cfg["bat_parent"]["historical_receipts"]
    assert len(hist)==pin["history_count"]==67
    for n,d in {**hist,**pin["prior_extra"]}.items():
        assert sha(f.read(n))==d and (out/n).read_bytes()==f.read(n)
receipt={"schema":"BAU_R3_LEAN_OBSTRUCTION_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":pin["runner_id"],"failed_step":pin["failed_step"],"classification":pin["classification"],"job_log_sha256":sha(log),"candidate_blob":blob(candidate),"repaired_candidate_blob":blob(repaired),"repaired_candidate_sha256":sha(repaired),"full_files":len(idx),"compact_files":pin["compact_files"],"history_count":len(hist),"prior_extra_count":len(pin["prior_extra"]),"protected_axioms":pin["protected_axioms"],"observed_errors":1,"obstructed_declarations":4,"direct_called":False,"current_candidate_lean_certified":False}
(out/"bau-r3-lean-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("BAU_R3_EXACT_LEAN_OBSTRUCTION_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
