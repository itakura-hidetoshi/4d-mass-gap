#!/usr/bin/env python3
"""Re-evaluate actual failed R1 and R2 evidence; admit two exact propext spans."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
pack=json.loads(Path(os.environ["PACK"]).read_text())
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs): return None
def fetch(aid,size,digest,head,run_id):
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
def audit(head,run_id,job_id,fullspec,compactspec,counts):
    run=read("/actions/runs/"+str(run_id));job=read("/actions/jobs/"+str(job_id))
    assert run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="failure"
    assert job["run_id"]==run_id and job["status"]=="completed" and job["conclusion"]=="failure"
    assert any("Evaluate full source" in x["name"] and x["conclusion"]=="failure" for x in job["steps"])
    assert any("Preserve all candidate" in x["name"] and x["conclusion"]=="success" for x in job["steps"])
    _,full=fetch(*fullspec,head,run_id)
    compactraw,z=fetch(*compactspec,head,run_id)
    index=json.loads(z.read("full-evidence-index.json"))
    assert set(full.namelist())=={x["path"] for x in index}
    included=[x for x in index if x["included"]]
    assert set(z.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    nested=0
    for x in index:
        raw=full.read(x["path"])
        assert len(raw)==x["bytes"] and sha(raw)==x["sha256"]
        if x["included"]: assert raw==z.read(x["path"])
        elif x["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(raw)) as nz: assert nz.testzip() is None
            nested+=1
    assert (len(index),len(included),nested)==counts
    assert z.read("fixed-head.txt").decode().strip()==head
    return full,compactraw,z
h1="4e2ba57b7f5c1f4ce2a1e06ba699eda596dc5ff0"
h2="5c5bcccb5df54366d0890b72968ef199d88ff58d"
f1,c1,z1=audit(h1,48508124402,149019244649,
    (16383884163,1016079,"e86ecbd046e15f8b801f984adb97ec19e92fd4187f2f152932e3b3a7f74fc861"),
    (16383619299,34700,"e2a1c3490240d74dd5584eb4c712f51eb6d8b534f7e052b8968862400a89d3e7"),(23,19,4))
f2,c2,z2=audit(h2,48509995733,149025657849,
    (16385139973,1043694,"c39bfb057b35a53a7c534183dc1e6f8a14422e19230f2d4a93de6b1a7eda29ec"),
    (16386181622,29297,"0ea260e4c2ebd77d2131a2162d60d6ff30648fce8f4680d632a3195bdc6834ac"),(23,18,5))
assert f2.read("AZD-R1-compact.zip")==c1
pins={"AZD/AZDR2A0/full-source-evaluation.json":"378d4c99217a56ed0dae736cdbcfa5906fa582548edd2fc42096cc0f35ba006b",
"AZD/AZDR2A0/mcp-observation-1.json":"029e03ddc02ccc3a0626b04d7160ad140b8516ea15624f8a379e6d9b3c42247a",
"AZD/AZDR2A0/receipt.json":"49f2101624f7df183d18ff38c583b1d51fe8cf66ef0f8354dec0443d90608914",
"internal-repair/AZDR2A0/whole-source-repair-plan.json":"ba2dceec232743bbcfcf03c29df6fee1fa00521ee60329d15fbf4f60e68db707",
"observed-axiom-preservation.json":"98b068b60399855c83709131a04c6685c8d91f0f1c8fe5a17b32e4f51caa179f",
"summary.json":"608abefd7bda859b3816580d80c3ec2a85eed743b9cb68f6b1b00932b53561aa",
"azd-r1-repair-replay.json":"714d66bda4b70276d0f62e55dff6537f65d6fab6e4697a592e9fedfcf1fe27d3"}
for name,digest in pins.items(): assert sha(z2.read(name))==digest
def terminal(z,pref,lines,expected_blob,expected_sha):
    source=z.read(pref+"Candidate.lean")
    assert blob(source)==expected_blob and sha(source)==expected_sha
    cov=json.loads(z.read(pref+"full-source-evaluation.json"));rec=json.loads(z.read(pref+"receipt.json"))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,lines] and cov["accounted_declarations"]==15
    assert cov["source_sha256"]==sha(source) and rec["full_source_evaluation"]==cov
    assert rec["failure_stage"]=="real_lean_mcp" and rec["direct_called"] is False
    raw=json.loads(z.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
    assert {r["name"] for r in cov["rows"]}==set(pack["groups"][0]["declarations"])
    protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert len(protected)==11 and all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    assert protected==json.loads(z.read("observed-axiom-preservation.json"))["axioms"]
    return source,cov,protected
s1,cov1,p1=terminal(z1,"AZD/AZDR1A0/",273,"deee7a5fc9e4a669b6942b3ac1e859fb09f64257","3a1511ea2a7ce63812aff06886f2b3e6401c2d756689ab66d59b8d7c7b17d1ad")
s2,cov2,p2=terminal(z2,"AZD/AZDR2A0/",277,"43e6cfd2132e0b4330ea30e0c6503734c20ceb68","e8d6a5d923e4a17bb98f9e765a2f1684fb343f1688517e439edbd2908b497c0a")
assert p1==p2
r1=json.loads(z2.read("azd-r1-repair-replay.json"))
assert r1["source_blob"]==blob(s1) and r1["revised_blob"]==blob(s2) and r1["revised_sha256"]==sha(s2)
assert r1["protected_axioms"]==p1 and r1["target_contract_preserved"] and r1["terminal"]
cl=json.loads(z2.read("internal-repair/AZDR2A0/whole-source-repair-plan.json"))["classifications"]
assert list(cl.values()).count("clean")==11 and list(cl.values()).count("direct")==1 and list(cl.values()).count("dependency_obstruction")==3
errors=[d for d in cov2["all_diagnostics"] if d["severity"]=="error"]
assert sorted(d["line"] for d in errors)==[79,86] and len(cov2["all_diagnostics"])==2
assert all("'change' tactic failed" in d["message"] and "is not definitionally equal to target" in d["message"] for d in errors)
def contract(text):
    starts=list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37AZD_\w+)\b",text))
    assert len(starts)==15
    rows=[]
    for i,m in enumerate(starts):
        block=text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)]
        header,body=re.split(r"\s*:=",block,maxsplit=1)
        rows.append((m.group(2),header,block if m.group(1)=="def" else tuple(l for l in body.splitlines()[1:] if l and not l[0].isspace())))
    return text[:starts[0].start()],rows

repairs=json.loads("[[\"      change (p.1 f ≠ p.2 f) ↔ True\",\"      apply propext\\n      change (p.1 f ≠ p.2 f) ↔ True\"],[\"      change (p.1 f ≠ p.2 f) ↔ False\",\"      apply propext\\n      change (p.1 f ≠ p.2 f) ↔ False\"]]")
revised=s2.decode()
for old,new in repairs:
    assert revised.count(old)==1
    revised=revised.replace(old,new,1)
assert contract(revised)==contract(s2.decode())==contract(s1.decode())
new=revised.encode()
seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
assert new==seed and len(new.splitlines())==279
assert blob(new)=="e87e955c9dc9c6521e95ec698354c28ded238235" and sha(new)=="2236e465d597c7b658dcef1e55920ff72be9e518ab47cf74b4f0437740e95f1a"
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
(out/"AZD-R2-compact.zip").write_bytes(c2)
receipt={"source_head":h2,"run":48509995733,"job":149025657849,"source_blob":blob(s2),"source_sha256":sha(s2),"revised_blob":blob(new),"revised_sha256":sha(new),"terminal":True,"target_contract_preserved":True,"protected_axioms":p2,"classifications":cl,"repair_spans":2,"full_index_verified":23,"compact_files_verified":18,"nested_crc_verified":5,"full_original_downloaded_in_this_run":True,"full_original_repeated_in_output":False,"full_artifact":16385139973,"compact_artifact":16386181622,"r1_replayed":True,"r1_replay_sha256":pins["azd-r1-repair-replay.json"],"pins":pins}
(out/"azd-r2-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AZD_R1_R2_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
