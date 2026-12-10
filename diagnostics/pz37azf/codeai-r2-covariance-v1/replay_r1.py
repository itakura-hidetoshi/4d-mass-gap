#!/usr/bin/env python3
"""Rebind actual failed AZF R1 evidence; admit two exact proof-only repairs."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
pack=json.loads(Path(os.environ["PACK"]).read_text())
head="bf3fc28675621e8b85e08caf65cec0babf445d35"
run_id=48523479281
job_id=149072129826
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs): return None
def fetch(aid,size,digest):
    a=read("/actions/artifacts/"+str(aid))
    assert a["id"]==aid and a["size_in_bytes"]==size and a["digest"]=="sha256:"+digest and not a["expired"]
    assert a["workflow_run"]["id"]==run_id and a["workflow_run"]["head_sha"]==head
    try:
        urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(aid)+"/zip",headers=headers),timeout=30)
        raise RuntimeError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as r:
        b=r.read(size+1)
    assert len(b)==size and sha(b)==digest
    z=zipfile.ZipFile(io.BytesIO(b));assert z.testzip() is None
    return b,z
run=read("/actions/runs/"+str(run_id));job=read("/actions/jobs/"+str(job_id))
assert run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==run_id and job["status"]=="completed" and job["conclusion"]=="failure"
assert any("Evaluate full source" in x["name"] and x["conclusion"]=="failure" for x in job["steps"])
assert any("Preserve all candidate" in x["name"] and x["conclusion"]=="success" for x in job["steps"])
_,full=fetch(16392928147,927757,"de612c693f6a7c5ee277713ae57d2deb5efadc095f86cad699f7e59bd9ceb6a0")
compactraw,z=fetch(16392738377,29489,"ab3b9bf5596f8dda7c3199babf76a6d3af8b3f270b02a1d8b9bc5a7c50b8c847")
index=json.loads(z.read("full-evidence-index.json"))
assert len(index)==21 and len({x["path"] for x in index})==21 and set(full.namelist())=={x["path"] for x in index}
included=[x for x in index if x["included"] is True]
assert len(included)==17 and set(z.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
nested=0
for x in index:
    raw=full.read(x["path"])
    assert len(raw)==x["bytes"] and sha(raw)==x["sha256"]
    if x["included"]: assert raw==z.read(x["path"])
    elif x["path"].endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(raw)) as nz: assert nz.testzip() is None
        nested+=1
assert nested==4
pref="AZF/AZFR1A0/"
source=z.read(pref+"Candidate.lean")
assert blob(source)=="3152cdec42fa6767f9d13b95143bd199b2813ed9"
assert sha(source)=="6bd24e400f95ee8c082d8173cced2bb85be00e5126457be7ea14d061c0586214"
assert z.read("fixed-head.txt").decode().strip()==head
pins={pref+"full-source-evaluation.json":"0cef98e8cfd5b725151fa37d3f1b5a359821745cd15bb1d3fec1e17f3b9c88f4",
      pref+"mcp-observation-1.json":"75937073dccfd4ef948b04d8cc6dabe1bca741748c7dc77172cf803d61f31b11",
      pref+"receipt.json":"e6d1467bce7bafbe82e6bbf4a8f1c4c415ae1244b20f9238f7a63a53859cc1ba",
      "internal-repair/AZFR1A0/whole-source-repair-plan.json":"e4c4c3b00cacc6241b6bae4636f6ea78182f01c5809ae13e620655074a14c651",
      "observed-axiom-preservation.json":"b8d6d39d193ac0bd03b1e6a0dab56f25eb52875b85d5c1b04f193524e5697f6b",
      "summary.json":"a97685248eac9a3bb3552f67a0634d8c1198b8d7fa3994df8c46c7881a936788",
      "aze-parent-replay.json":"2d686656a1fd21f4f15733099c7e1a019c7cc5d5abec252657994d12bdd41c59"}
for name,digest in pins.items(): assert sha(z.read(name))==digest
cov=json.loads(z.read(pref+"full-source-evaluation.json"));rec=json.loads(z.read(pref+"receipt.json"))
assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,201] and cov["accounted_declarations"]==11
assert cov["source_sha256"]==sha(source) and rec["full_source_evaluation"]==cov
assert rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False
raw=json.loads(z.read(pref+"mcp-observation-1.json"))["result"]
payload=json.loads(raw["content"][0]["text"])
assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
assert {r["name"] for r in cov["rows"]}==set(pack["groups"][0]["declarations"])
protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
assert len(protected)==6 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
assert protected==json.loads(z.read("observed-axiom-preservation.json"))["axioms"]
cl=json.loads(z.read("internal-repair/AZFR1A0/whole-source-repair-plan.json"))["classifications"]
assert list(cl.values()).count("clean")==6 and list(cl.values()).count("direct")==2 and list(cl.values()).count("dependency_obstruction")==3 and len(cl)==11
for suffix in ("refresh_product","centered_refresh_bound"):
    assert cl["MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_"+suffix]=="direct"
for suffix in ("covariance_identity","genuine_covariance_decay","uniform_distance_covariance"):
    assert cl["MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_"+suffix]=="dependency_obstruction"
errors=[d for d in cov["all_diagnostics"] if d["severity"]=="error"]
assert len(cov["all_diagnostics"])==len(errors)==2 and {e["line"] for e in errors}=={66,102}
assert any(e["line"]==66 and "Did not find an occurrence of the pattern" in e["message"] and "(H * O)" in e["message"] for e in errors)
assert any(e["line"]==102 and "unsolved goals" in e["message"] and "∂mu" in e["message"] for e in errors)
def contract(text):
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37AZF_\w+)\b",text))
    assert len(starts)==11
    rows=[]
    for i,m in enumerate(starts):
        block=text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
        header,body=re.split(r"\s*:=",block,maxsplit=1)
        rows.append((m.group(2),header,block if m.group(1)=="def" else tuple(l for l in body.splitlines()[1:] if l and not l[0].isspace())))
    return text[:starts[0].start()],rows

spans=[("  rw [integral_map_of_stronglyMeasurable hp.measurable (hH.mul hO).stronglyMeasurable,\n    integral_map_of_stronglyMeasurable hp.measurable hO.stronglyMeasurable]","  have hprod : Continuous (fun V : Cfg => H V * O V) := hH.mul hO\n  have hmap : (∫ V, (fun U : Cfg => H U * O U) V ∂Measure.map (Patch D A) (Law beta D A)) =\n      ∫ x, (fun U : Cfg => H U * O U) (Patch D A x) ∂Law beta D A :=\n    integral_map_of_stronglyMeasurable hp.measurable hprod.stronglyMeasurable\n  rw [hmap, integral_map_of_stronglyMeasurable hp.measurable hO.stronglyMeasurable]"),("    rw [integral_sub hc hi, p4Q2PZ37AZF_refresh_invariance beta D S hDS A O hcont]\n    simp","    rw [integral_sub hc hi, p4Q2PZ37AZF_refresh_invariance beta D S hDS A O hcont]\n    simp\n    rfl")]
revised=source.decode()
for old,replacement in spans:
    assert revised.count(old)==1
    revised=revised.replace(old,replacement,1)
assert contract(revised)==contract(source.decode())
new=revised.encode()
seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
assert new==seed and len(new.splitlines())==205
assert blob(new)=="a6eb437f5ab889294fd955d61111c08d3b2c78c0" and sha(new)=="001ed414080b1edc97fe68dfce164c9bf4f1ee132957b45943bf3cd3d9780078"
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
(out/"AZF-R1-compact.zip").write_bytes(compactraw)
receipt={"source_head":head,"run":run_id,"job":job_id,"source_blob":blob(source),"source_sha256":sha(source),"revised_blob":blob(new),"revised_sha256":sha(new),"terminal":True,"target_contract_preserved":True,"protected_axioms":protected,"classifications":cl,"repair_spans":2,"full_index_verified":len(index),"compact_files_verified":len(included),"nested_crc_verified":nested,"full_original_downloaded_in_this_run":True,"full_original_repeated_in_output":False,"full_artifact":16392928147,"compact_artifact":16392738377,"pins":pins}
(out/"azf-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZF_R1_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
