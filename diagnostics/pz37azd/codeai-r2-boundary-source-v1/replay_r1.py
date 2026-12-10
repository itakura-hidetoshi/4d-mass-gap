#!/usr/bin/env python3
"""Rebind the exact failed AZD R1 full and compact evidence; admit only three proof spans."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
ROOT=Path.cwd()
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
pack=json.loads(Path(os.environ["PACK"]).read_text())
head="4e2ba57b7f5c1f4ce2a1e06ba699eda596dc5ff0"
run_id=48508124402
job_id=149019244649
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
fullraw,full=fetch(16383884163,1016079,"e86ecbd046e15f8b801f984adb97ec19e92fd4187f2f152932e3b3a7f74fc861")
compactraw,z=fetch(16383619299,34700,"e2a1c3490240d74dd5584eb4c712f51eb6d8b534f7e052b8968862400a89d3e7")
index=json.loads(z.read("full-evidence-index.json"))
assert len(index)==23 and set(full.namelist())=={x["path"] for x in index}
included=[x for x in index if x["included"]]
assert len(included)==19 and set(z.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
nested=0
for x in index:
    raw=full.read(x["path"])
    assert len(raw)==x["bytes"] and sha(raw)==x["sha256"]
    if x["included"]: assert raw==z.read(x["path"])
    elif x["path"].endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(raw)) as nz: assert nz.testzip() is None
        nested+=1
assert nested==4
pref="AZD/AZDR1A0/"
source=z.read(pref+"Candidate.lean")
assert blob(source)=="deee7a5fc9e4a669b6942b3ac1e859fb09f64257"
assert sha(source)=="3a1511ea2a7ce63812aff06886f2b3e6401c2d756689ab66d59b8d7c7b17d1ad"
assert z.read("fixed-head.txt").decode().strip()==head
pins={pref+"full-source-evaluation.json":"d027cdc2c3f254b1eabb27298505fdb216bb7a02a0f02f91e68b2a341c2ac9ff",
      pref+"mcp-observation-1.json":"c5ee9daa7fa938692be5a7990091f64f216ff00d698fb5f59b0b876bd3b0dc14",
      pref+"receipt.json":"57544fbd6056045c40986fd419e4ad0e26d050c52ac059e08af958bf4b4c1ae7",
      "internal-repair/AZDR1A0/whole-source-repair-plan.json":"39e707bbb701ec4a3523c9c235ce96d536daf0f3b6f0bc621a7062850f989dfd",
      "observed-axiom-preservation.json":"68cf12e20732d3678930ac8e8841d2ecf4f12382e6ab3cdbe985f4e83330fcd6",
      "internal-repair/AZDR1A0/line-229/trials.json":"c6b6cbda54a6101db29ba89272cec9d9b7c113a0cd2fa420a942c8a21639dd3b",
      "summary.json":"f25772f6e930ff8aa1a3e5686b2feabf4b671452f4a253a5113e6853355fea37"}
for name,digest in pins.items(): assert sha(z.read(name))==digest
cov=json.loads(z.read(pref+"full-source-evaluation.json"));rec=json.loads(z.read(pref+"receipt.json"))
assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,273] and cov["accounted_declarations"]==15
assert cov["source_sha256"]==sha(source) and rec["full_source_evaluation"]==cov
assert rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False
raw=json.loads(z.read(pref+"mcp-observation-1.json"))["result"]
payload=json.loads(raw["content"][0]["text"])
assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
assert {r["name"] for r in cov["rows"]}==set(pack["groups"][0]["declarations"])
protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
assert len(protected)==11 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
assert protected==json.loads(z.read("observed-axiom-preservation.json"))["axioms"]
plan=json.loads(z.read("internal-repair/AZDR1A0/whole-source-repair-plan.json"))
cl=plan["classifications"];assert list(cl.values()).count("clean")==11 and list(cl.values()).count("direct")==2 and list(cl.values()).count("dependency_obstruction")==2
errors=[d for d in cov["all_diagnostics"] if d["severity"]=="error"]
assert sorted(d["line"] for d in errors)==[77,82,229]
assert "unsolved goals" in errors[0]["message"] or any("unsolved goals" in d["message"] for d in errors)
assert any("add_le_add_left" in d["message"] and "Application type mismatch" in d["message"] for d in errors)
def contract(text):
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37AZD_\w+)\b",text))
    assert len(starts)==15
    rows=[]
    for i,m in enumerate(starts):
        block=text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
        header,body=re.split(r"\s*:=",block,maxsplit=1)
        rows.append((m.group(2),header,block if m.group(1)=="def" else tuple(l for l in body.splitlines()[1:] if l and not l[0].isspace())))
    return text[:starts[0].start()],rows

repairs=json.loads("[[\"    have he : Bad f =ᵐ[mu] (Set.univ : Set P) := by\\n      filter_upwards [ha,hb] with p hp hq\\n      simp [p4Q2PZ37AZC_bad,hp,hq,h]\",\"    have he : Bad f =ᵐ[mu] (Set.univ : Set P) := by\\n      filter_upwards [ha,hb] with p hp hq\\n      change (p.1 f ≠ p.2 f) ↔ True\\n      rw [hp,hq]\\n      exact ⟨fun _ => trivial, fun _ => h⟩\"],[\"    have he : Bad f =ᵐ[mu] (∅ : Set P) := by\\n      filter_upwards [ha,hb] with p hp hq\\n      simp [p4Q2PZ37AZC_bad,hp,hq,h]\",\"    have he : Bad f =ᵐ[mu] (∅ : Set P) := by\\n      filter_upwards [ha,hb] with p hp hq\\n      change (p.1 f ≠ p.2 f) ↔ False\\n      rw [hp,hq]\\n      exact ⟨h, False.elim⟩\"],[\"    exact h.trans (add_le_add_left (p4Q2PZ37AZD_interior_transfer beta S gamma e) _)\",\"    exact h.trans (add_le_add (le_refl (U beta S A B e)) (p4Q2PZ37AZD_interior_transfer beta S gamma e))\"]]")
revised=source.decode()
for old,new in repairs:
    assert revised.count(old)==1
    revised=revised.replace(old,new,1)
assert contract(revised)==contract(source.decode())
new=revised.encode()
seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
assert new==seed and len(new.splitlines())==277
assert blob(new)=="43e6cfd2132e0b4330ea30e0c6503734c20ceb68" and sha(new)=="e8d6a5d923e4a17bb98f9e765a2f1684fb343f1688517e439edbd2908b497c0a"
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
(out/"AZD-R1-compact.zip").write_bytes(compactraw)
receipt={"source_head":head,"run":run_id,"job":job_id,"source_blob":blob(source),"source_sha256":sha(source),"revised_blob":blob(new),"revised_sha256":sha(new),"terminal":True,"target_contract_preserved":True,"protected_axioms":protected,"classifications":cl,"repair_spans":len(repairs),"full_index_verified":len(index),"compact_files_verified":len(included),"nested_crc_verified":nested,"full_original_downloaded_in_this_run":True,"full_original_repeated_in_output":False,"full_artifact":16383884163,"compact_artifact":16383619299,"pins":pins}
(out/"azd-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZD_R1_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
