#!/usr/bin/env python3
"""Rebind actual failed AZE R1 evidence; admit one exact proof-only repair."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
pack=json.loads(Path(os.environ["PACK"]).read_text())
head="6788fd8a150774d148a45d82b2599be32f02223e"
run_id=48516949401
job_id=149049517074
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
_,full=fetch(16391247309,979983,"33798d104cd92ee4acacb43fb603e00f8575c416851fd23e95e22aa0d8392316")
compactraw,z=fetch(16391531482,24686,"f56ffe6f3fe8f1c81c148c88c4659afab344dc9df32545d7c927f497c4cc1d11")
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
pref="AZE/AZER1A0/"
source=z.read(pref+"Candidate.lean")
assert blob(source)=="8c2b7b9fbff382bed0854bcc8f974db1c65260a2"
assert sha(source)=="a2d1747a705872e1ed3e090d6c154024190f3c8e013d69aa5ef4d4ef65435e3d"
assert z.read("fixed-head.txt").decode().strip()==head
pins={pref+"full-source-evaluation.json":"7843fe17851034c3e6a5c99f9a6458ea8ff9fe00dcd0c9220011ce3aeeb090bf",
      pref+"mcp-observation-1.json":"9d69a8d66f32cb73f4349cdc0dd1e92aa56a44d82b70cad135e3aed004e06630",
      pref+"receipt.json":"6d65a47836fec071483761b210ed6c3e430b305cb5a40ee17d0b220de542e0db",
      "internal-repair/AZER1A0/whole-source-repair-plan.json":"0ce9dcb798050358828ab2d8c067796bfa1803a13768afc83fca3acf00430a14",
      "observed-axiom-preservation.json":"87de77dbbf88823783bea715be1d53b3e04b2236de8cf57bb370a598bab89af6",
      "summary.json":"ae4dbc10a830fbf3ae9951682b2703bf61a44b20ddca9a982bf463cd6b02a597",
      "azd-parent-replay.json":"b6d8f8152dfbe31e1ac859aea83ba20766cf8b98ea992fa0b54d69427a68afa3"}
for name,digest in pins.items(): assert sha(z.read(name))==digest
cov=json.loads(z.read(pref+"full-source-evaluation.json"));rec=json.loads(z.read(pref+"receipt.json"))
assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,180] and cov["accounted_declarations"]==11
assert cov["source_sha256"]==sha(source) and rec["full_source_evaluation"]==cov
assert rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False
raw=json.loads(z.read(pref+"mcp-observation-1.json"))["result"]
payload=json.loads(raw["content"][0]["text"])
assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
assert {r["name"] for r in cov["rows"]}==set(pack["groups"][0]["declarations"])
protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
assert len(protected)==9 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
assert protected==json.loads(z.read("observed-axiom-preservation.json"))["axioms"]
cl=json.loads(z.read("internal-repair/AZER1A0/whole-source-repair-plan.json"))["classifications"]
assert list(cl.values()).count("clean")==9 and list(cl.values()).count("direct")==1 and list(cl.values()).count("dependency_obstruction")==1
assert cl["MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_reach_mono"]=="direct"
assert cl["MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_uniform_observable_comparison"]=="dependency_obstruction"
errors=[d for d in cov["all_diagnostics"] if d["severity"]=="error"]
assert len(cov["all_diagnostics"])==1 and len(errors)==1 and errors[0]["line"]==133
assert "Type mismatch" in errors[0]["message"] and "Reach S B 0 e → Reach S C 0 e" in errors[0]["message"]
def contract(text):
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37AZE_\w+)\b",text))
    assert len(starts)==11
    rows=[]
    for i,m in enumerate(starts):
        block=text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
        header,body=re.split(r"\s*:=",block,maxsplit=1)
        rows.append((m.group(2),header,block if m.group(1)=="def" else tuple(l for l in body.splitlines()[1:] if l and not l[0].isspace())))
    return text[:starts[0].start()],rows

old="  | zero => exact hBC"
replacement="  | zero =>\n    change e ∈ B → e ∈ C\n    exact fun he => hBC he"
assert source.decode().count(old)==1
revised=source.decode().replace(old,replacement,1)
assert contract(revised)==contract(source.decode())
new=revised.encode()
seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
assert new==seed and len(new.splitlines())==182
assert blob(new)=="80fae5e5cd9dde673a2770dcb67225ff0c7d0848" and sha(new)=="6a02e446619832f63fc4fc872c6dfe8791c1ed7bde7497a9ee264dd4c2990f9f"
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
(out/"AZE-R1-compact.zip").write_bytes(compactraw)
receipt={"source_head":head,"run":run_id,"job":job_id,"source_blob":blob(source),"source_sha256":sha(source),"revised_blob":blob(new),"revised_sha256":sha(new),"terminal":True,"target_contract_preserved":True,"protected_axioms":protected,"classifications":cl,"repair_spans":1,"full_index_verified":len(index),"compact_files_verified":len(included),"nested_crc_verified":nested,"full_original_downloaded_in_this_run":True,"full_original_repeated_in_output":False,"full_artifact":16391247309,"compact_artifact":16391531482,"pins":pins}
(out/"aze-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZE_R1_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
