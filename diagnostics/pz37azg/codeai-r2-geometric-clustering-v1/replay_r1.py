#!/usr/bin/env python3
"""Rebind actual failed AZG R1 evidence; admit one exact proof-only repair."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
pack=json.loads(Path(os.environ["PACK"]).read_text())
head="b82b150c2be7110890848186f44211aae609a288"
run_id=48531798506
job_id=149100966596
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
_,full=fetch(16399448231,898024,"aaf8368f4c3e40ab5e21906ff4e80c040996581c05af0f4cbc700fb6c959e541")
compactraw,z=fetch(16398858587,26062,"2eb87295f3cf1db478d826277ef8e3cd8f60626905abed32eadca558f2ab7244")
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
pref="AZG/AZGR1A0/"
source=z.read(pref+"Candidate.lean")
assert blob(source)=="92c0d0886efafb6fc03875f9f8386bedd91122aa"
assert sha(source)=="c452949686b6d721783708b1a17ab4b6d39d925cf3a51b3e4b620e166c1a204a"
assert z.read("fixed-head.txt").decode().strip()==head
pins={pref+"full-source-evaluation.json":"851e29b1789f21aa91a33cce720b35c8099080ec4b1df8394d20a4047f185c54",
      pref+"mcp-observation-1.json":"1c7b9a968c77496b575c3d0547583786856835c6819aa2401ee5acc0c222dc49",
      pref+"receipt.json":"8948ddab851e6045d38325685f114e623a8a96a669f30f67a70da83d235d988d",
      "internal-repair/AZGR1A0/whole-source-repair-plan.json":"aab51c100754f150be40b7a8cd1448de840f860f1c150874122118d6113e9336",
      "observed-axiom-preservation.json":"39d896a58de25ac3e9b3af941154354615046543613fbfcb717d2abbf2aae80d",
      "summary.json":"3e0def745627f3b0613438443d6e9b22eceb79ebb015bc1a82187e5c1e53e201",
      "azf-parent-replay.json":"6cad6f464a358d8e8ab2792d8454439867203355c22dbb253dc7624d2525bd01"}
for name,digest in pins.items(): assert sha(z.read(name))==digest
cov=json.loads(z.read(pref+"full-source-evaluation.json"));rec=json.loads(z.read(pref+"receipt.json"))
assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,209] and cov["accounted_declarations"]==15
assert cov["source_sha256"]==sha(source) and rec["full_source_evaluation"]==cov
assert rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False
raw=json.loads(z.read(pref+"mcp-observation-1.json"))["result"]
payload=json.loads(raw["content"][0]["text"])
assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
assert {r["name"] for r in cov["rows"]}==set(pack["groups"][0]["declarations"])
protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
assert len(protected)==11 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
assert protected==json.loads(z.read("observed-axiom-preservation.json"))["axioms"]
cl=json.loads(z.read("internal-repair/AZGR1A0/whole-source-repair-plan.json"))["classifications"]
assert list(cl.values()).count("clean")==11 and list(cl.values()).count("direct")==1 and list(cl.values()).count("dependency_obstruction")==3 and len(cl)==15
assert cl["MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_mono"]=="direct"
for suffix in ("ball_boundary_nonreach","ball_covariance","coordinate_covariance"):
    assert cl["MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_"+suffix]=="dependency_obstruction"
errors=[d for d in cov["all_diagnostics"] if d["severity"]=="error"]
assert len(cov["all_diagnostics"])==len(errors)==1 and errors[0]["line"]==53
assert "Invalid field `trans`" in errors[0]["message"] and "m ≤ m + k → Ball F m ⊆ Ball F (m + k)" in errors[0]["message"]
def contract(text):
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37AZG_\w+)\b",text))
    assert len(starts)==15 and len({m.group(2) for m in starts})==15
    assert [m.start() for m in starts]==[m.start() for m in re.finditer(r"(?m)^(?:def|theorem)\s+\w+",text)]
    rows=[]
    for i,m in enumerate(starts):
        block=text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
        if m.group(1)=="def":
            rows.append((m.group(2),block))
        else:
            header,body=re.split(r"\s*:=",block,maxsplit=1)
            rows.append((m.group(2),header,tuple(l for l in body.splitlines()[1:] if l and not l[0].isspace())))
    return text[:starts[0].start()],rows,tuple(re.findall(r"(?m)^import .+$",text)),tuple(re.findall(r"(?m)^#print axioms (\S+)\s*$",text))

old="  | succ k ih => exact ih.trans (p4Q2PZ37AZG_ball_step F (m+k))"
replacement="  | succ k ih =>\n    exact (ih (by omega)).trans (p4Q2PZ37AZG_ball_step F (m+k))"
assert source.decode().count(old)==1
revised=source.decode().replace(old,replacement,1)
assert contract(revised)==contract(source.decode())
new=revised.encode()
seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
assert new==seed and len(new.splitlines())==210
assert blob(new)=="94ad35575da97e68941996ccdb03fc186e8a02e9" and sha(new)=="de5587bb568243a9da55865fc5d8f5527b169ffc3992917c52cbb17c8cfd3772"
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
(out/"AZG-R1-compact.zip").write_bytes(compactraw)
receipt={"source_head":head,"run":run_id,"job":job_id,"source_blob":blob(source),"source_sha256":sha(source),"revised_blob":blob(new),"revised_sha256":sha(new),"terminal":True,"target_contract_preserved":True,"protected_axioms":protected,"classifications":cl,"repair_spans":1,"full_index_verified":len(index),"compact_files_verified":len(included),"nested_crc_verified":nested,"full_original_downloaded_in_this_run":True,"full_original_repeated_in_output":False,"full_artifact":16399448231,"compact_artifact":16398858587,"pins":pins}
(out/"azg-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZG_R1_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
