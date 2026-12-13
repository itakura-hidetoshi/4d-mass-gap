#!/usr/bin/env python3
"""Preserve and re-observe BAU R1 select-only failure; bind the exact R2 repair."""
import hashlib,json,os,urllib.request,urllib.error
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pack_path=Path(os.environ["PACK"]); pack=json.loads(pack_path.read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["bau_r1_infrastructure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldroot=Path("_bau_r1_history")
oldpath=oldroot/"diagnostics/pz37bau/codeai-r1-yoshida-volume-uniform-l2-mlsi-v1"
newpath=pack_path.parent
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def download(path,limit):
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
r=read("/actions/runs/"+str(pin["run"])); j=read("/actions/jobs/"+str(pin["job"])); k=read("/actions/jobs/"+str(pin["skipped_job"]))
assert r["head_sha"]==pin["head"] and r["status"]=="completed" and r["conclusion"]=="failure"
assert j["run_id"]==pin["run"] and j["runner_id"]==pin["runner_id"] and j["conclusion"]=="failure"
assert [(s["number"],s["name"]) for s in j["steps"] if s["conclusion"]=="failure"]==[(pin["failed_step"],pin["failed_step_name"])]
assert k["run_id"]==pin["run"] and k["conclusion"]=="skipped"
assert read("/actions/runs/"+str(pin["run"])+"/artifacts")["total_count"]==pin["artifact_count"]==0
log=download("/actions/jobs/"+str(pin["job"])+"/logs",8*1024*1024)
assert ("EXPECTED_RUN: "+str(pin["wrong_publication_run"])).encode() in log
assert pin["observed_error"].encode() in log and pin["worker_id"].encode() in log
assert b"CODEAI_INTERNAL_OBSERVATION" not in log
assert cfg["baseline_ci"]["run_id"]==pin["correct_publication_run"]
oldpack=(oldpath/"pack-r1.json").read_bytes()
assert blob(oldpack)==pin["pack_blob"]
op=json.loads(oldpack)
assert all(op[key]==pack[key] for key in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="bau_r1_infrastructure"}
assert op["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
candidate=(oldpath/"candidate.lean.txt").read_bytes()
assert candidate==(newpath/"candidate.lean.txt").read_bytes()
assert blob(candidate)==pin["candidate_blob"]==op["groups"][0]["candidates"][0]["blob"]==pack["groups"][0]["candidates"][0]["blob"]
assert blob((oldpath/"run_codeai.py").read_bytes())==pin["evaluator_blob"]
assert blob((oldpath/"audit_parent.py").read_bytes())==pin["audit_blob"]
assert (oldpath/"audit_parent.py").read_bytes()==(newpath/"audit_parent.py").read_bytes()
assert blob((oldroot/".github/workflows/lean-warm-sandbox-reusable-bau-codeai-r1-yoshida-volume-uniform-l2-mlsi-v1.yml").read_bytes())==pin["workflow_blob"]
oldouter=(oldroot/".github/workflows/pz37bau-codeai-r1-yoshida-volume-uniform-l2-mlsi-v1.yml").read_bytes()
assert blob(oldouter)==pin["outer_blob"]
expected=oldouter.decode().replace("diagnostics/pz37bau/codeai-r1-yoshida-volume-uniform-l2-mlsi-v1","diagnostics/pz37bau/codeai-r2-yoshida-volume-uniform-l2-mlsi-v1").replace("pz37bau-codeai-r1-yoshida-volume-uniform-l2-mlsi-v1","pz37bau-codeai-r2-yoshida-volume-uniform-l2-mlsi-v1").replace("lean-warm-sandbox-reusable-bau-codeai-r1-yoshida-volume-uniform-l2-mlsi-v1","lean-warm-sandbox-reusable-bau-codeai-r2-yoshida-volume-uniform-l2-mlsi-v1").replace("L2 MLSI R1","L2 MLSI R2").replace("Select exact BAU R1 pack","Select exact BAU R2 pack").replace("pack-r1.json","pack-r2.json").replace("EXPECTED_BATE","EXPECTED_BASE").replace("49137784753","49137782753")
assert (Path(".github/workflows/pz37bau-codeai-r2-yoshida-volume-uniform-l2-mlsi-v1.yml")).read_text()==expected
assert 'EXPECTED_RUN: "49137782753"' in expected and "49137784753" not in expected and 'published["pr"]==7784' in expected
receipt={"schema":"BAU_R1_INFRASTRUCTURE_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"runner_id":pin["runner_id"],"worker_id":pin["worker_id"],"failed_step":pin["failed_step"],"classification":pin["classification"],"observed_error":pin["observed_error"],"job_log_sha256":sha(log),"artifact_count":0,"proof_observed":False,"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"wrong_publication_run":pin["wrong_publication_run"],"correct_publication_run":pin["correct_publication_run"],"current_candidate_lean_certified":False}
(out/"bau-r1-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("BAU_R1_EXACT_INFRASTRUCTURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
