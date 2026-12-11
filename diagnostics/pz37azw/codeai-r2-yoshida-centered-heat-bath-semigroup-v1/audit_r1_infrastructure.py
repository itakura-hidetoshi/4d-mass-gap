#!/usr/bin/env python3
"""Re-observe the actual AZW R1 pin failure without misclassifying it as a Lean proof failure."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]; pin=cfg["azw_r1_infrastructure_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def get(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def download(path,limit):
    req=urllib.request.Request(root+path,headers=headers)
    try:
        with urllib.request.build_opener(NoRedirect()).open(req,timeout=30) as res:
            data=res.read(limit+1)
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
        assert location.startswith("https://")
        with urllib.request.urlopen(location,timeout=60) as res:
            data=res.read(limit+1)
    assert len(data)<=limit
    return data
def archive(spec):
    a=get("/actions/artifacts/"+str(spec["artifact"]))
    assert not a["expired"] and a["size_in_bytes"]==spec["bytes"] and a["digest"]=="sha256:"+spec["digest"]
    assert a["workflow_run"]["id"]==pin["run"] and a["workflow_run"]["head_sha"]==pin["head"]
    raw=download("/actions/artifacts/"+str(spec["artifact"])+"/zip",spec["bytes"])
    assert len(raw)==spec["bytes"] and sha(raw)==spec["digest"]
    z=zipfile.ZipFile(io.BytesIO(raw)); assert z.testzip() is None
    return z
def j(z,n): return json.loads(z.read(n))
run=get("/actions/runs/"+str(pin["run"]))
job=get("/actions/jobs/"+str(pin["job"]))
assert run["head_sha"]==pin["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s for s in job["steps"]}
failed=steps[pin["failed_step_name"]]
assert failed["number"]==pin["failed_step"] and failed["conclusion"]=="failure"
for n in ["Bind pack and source pins","Re-evaluate exact AZV parent and all fixed historical actual archives","Restore Lean once","Restore mathlib once","Restore exact certified full project","Preserve all candidate and cache evidence","Preserve compact current audit companion"]:
    assert steps[n]["conclusion"]=="success",n
for n in ["Check exact restored AZV independently certified module","Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]:
    assert steps[n]["conclusion"]=="skipped",n
lograw=download("/actions/jobs/"+str(pin["job"])+"/logs",16*1024*1024)
if zipfile.is_zipfile(io.BytesIO(lograw)):
    with zipfile.ZipFile(io.BytesIO(lograw)) as z:
        assert z.testzip() is None
        log="\n".join(z.read(n).decode(errors="replace") for n in z.namelist() if not n.endswith("/"))
else:
    log=lograw.decode(errors="replace")
assert "AssertionError: "+pin["path"] in log
assert "FULL_HIT=true" in log
assert pin["classification"]=="infrastructure_mathlib_blob_pin_transcription" and pin["proof_observed"] is False and not pin["prior_protected_axioms"]
with archive(pin["full"]) as f, archive(pin["compact"]) as c:
    idx=j(c,"full-evidence-index.json")
    assert len(idx)==16 and len({x["path"] for x in idx})==16
    assert set(f.namelist())=={x["path"] for x in idx}
    assert set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for x in idx:
        raw=f.read(x["path"])
        assert x["included"] and len(raw)==x["bytes"] and sha(raw)==x["sha256"] and c.read(x["path"])==raw
    assert not any(n.startswith(("AZW/","GREEN/","internal-repair/")) for n in f.namelist())
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    oldraw=f.read("fixed-pack.json")
    assert sha(oldraw)==pin["fixed_pack_sha256"] and blob(oldraw)==pin["fixed_pack_blob"]
    assert sha(f.read("cache-inventory.json"))==pin["cache_inventory_sha256"]
    assert sha(f.read("azv-parent-replay.json"))==pin["parent_replay_sha256"]
    assert f.read("azv-parent-replay.json")== (out/"azv-parent-replay.json").read_bytes()
    for n,h in cfg["parent_sandbox"]["historical_receipts"].items():
        assert sha(f.read(n))==h and f.read(n)==(out/n).read_bytes()
    previous=json.loads(oldraw)
    prior_entry=previous["groups"][0]["candidates"][0]
    entry=pack["groups"][0]["candidates"][0]
    assert prior_entry["blob"]==entry["blob"]==pin["candidate_blob"]
    candidate=Path(entry["path"]).read_bytes()
    assert blob(candidate)==pin["candidate_blob"]
    assert len(candidate.splitlines())==154 and len(pack["groups"][0]["declarations"])==14
    assert previous["codeai_repair"]["mathlib_api"]["commit"]==cfg["mathlib_api"]["commit"]==pin["mathlib_commit"]
    old=previous["codeai_repair"]["mathlib_api"]["files"]
    new=cfg["mathlib_api"]["files"]
    assert old[pin["path"]]==pin["old_pin"] and new[pin["path"]]==pin["corrected_pin"]
    assert {n for n,v in old.items() if not re.fullmatch(r"[0-9a-f]{40}",v)}=={pin["path"]}
    assert all(re.fullmatch(r"[0-9a-f]{40}",v) for v in new.values())
    assert len(new)==103 and set(old)==set(new) and {n for n in old if old[n]!=new[n]}=={pin["path"]}
    old[pin["path"]]=pin["corrected_pin"]
    previous["groups"][0]["candidates"][0]=entry
    previous["codeai_repair"]["azw_r1_infrastructure_failure"]=pin
    assert previous==pack,"unexpected pack change beyond pin, candidate location and new historical evidence"
receipt={"head":pin["head"],"run":pin["run"],"job":pin["job"],"classification":pin["classification"],"candidate_blob":pin["candidate_blob"],"old_pin":pin["old_pin"],"corrected_pin":pin["corrected_pin"],"mathlib_commit":pin["mathlib_commit"],"failed_step":pin["failed_step"],"full_digest":pin["full"]["digest"],"compact_digest":pin["compact"]["digest"],"full_index_verified":16,"compact_files_verified":16,"parent_replay_sha256":pin["parent_replay_sha256"],"observed_job_log_sha256":sha(lograw),"observed_error":"AssertionError: "+pin["path"],"proof_observed":False,"protected_axioms":{},"full_original_repeated_in_output":False}
(out/"azw-r1-infrastructure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZW_R1_ACTUAL_INFRASTRUCTURE_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
