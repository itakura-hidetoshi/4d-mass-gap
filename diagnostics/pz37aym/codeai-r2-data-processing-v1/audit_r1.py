#!/usr/bin/env python3
"""Replay the exact terminal R1 failure and its two definitional composition closures."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
f=pack["codeai_repair"]["prior_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
run=read("/actions/runs/"+str(f["run"]))
job=read("/actions/jobs/"+str(f["job"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
a=read("/actions/artifacts/"+str(f["artifact"]))
assert a["size_in_bytes"]==f["bytes"] and a["digest"]=="sha256:"+f["digest"] and not a["expired"]
assert a["workflow_run"]["id"]==f["run"] and a["workflow_run"]["head_sha"]==f["head"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(f["artifact"])+"/zip",headers=headers),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as res:
    raw=res.read(f["bytes"]+1)
assert len(raw)==f["bytes"] and sha(raw)==f["digest"]
(out/"AYM-R1-original.zip").write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None
    assert z.read("fixed-head.txt").decode().strip()==f["head"]
    source=z.read("AYM/AYMR1A0/Candidate.lean")
    assert sha(source)==f["source_sha256"] and blob(source)==f["source_blob"] and len(source.splitlines())==f["source_lines"]
    assert source==Path("diagnostics/pz37aym/codeai-r2-data-processing-v1/candidate-r1.lean.txt").read_bytes()
    s=json.loads(z.read("summary.json"))
    assert s["head"]==f["head"] and s["baseline_commit"]==pack["baseline_commit"] and not s["winners"]
    assert len(s["records"])==1
    rec=s["records"][0]
    cov=rec["full_source_evaluation"]
    assert cov["complete"] and cov["terminal"] and not cov["partial"] and cov["observed_scope"]==[1,f["source_lines"]]
    assert cov["accounted_declarations"]==cov["expected_declarations"]==11 and not rec["direct_called"]
    assert cov["source_sha256"]==f["source_sha256"]
    assert cov==json.loads(z.read("AYM/AYMR1A0/full-source-evaluation.json"))
    ds=cov["all_diagnostics"]
    assert len(ds)==2
    for d,e in zip(ds,f["edits"]):
        assert d["severity"]=="error" and d["line"]==e["line"]
        assert "unsolved goals" in d["message"] and e["diagnostic"] in d["message"]
    rows={row["name"]:row for row in cov["rows"]}
    assert set(rows)==set(pack["groups"][0]["declarations"])
    standard={"Classical.choice","Quot.sound","propext"}
    protected={k:v["axioms"] for k,v in rows.items() if v["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and not v["diagnostics"]}
    assert len(protected)==f["protected_count"] and all(set(v)==standard for v in protected.values())
    direct=[k for k,v in rows.items() if v["diagnostics"]]
    deps=[k for k,v in rows.items() if v["status"]=="AXIOM_OBSTRUCTION" and not v["diagnostics"]]
    assert direct==[e["declaration"] for e in f["edits"]] and len(deps)==f["dependency_count"]
    assert all(set(rows[k]["axioms"])==standard|{"sorryAx"} for k in direct+deps)
    assert protected==json.loads(z.read("observed-axiom-preservation.json"))["axioms"]
    plan=json.loads(z.read("internal-repair/AYMR1A0/whole-source-repair-plan.json"))["classifications"]
    assert set(plan)==set(rows) and all(plan[k]=="clean" for k in protected) and all(plan[k]=="direct" for k in direct) and all(plan[k]=="dependency_obstruction" for k in deps)
    mcp=json.loads(z.read("AYM/AYMR1A0/mcp-observation-1.json"))["result"]
    paymoad=json.loads(mcp["content"][0]["text"])
    assert paymoad==mcp["structuredContent"]["result"] and not paymoad["partial"] and not paymoad["timed_out"]
    maps={}
    for item in paymoad["items"]:
        for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",item["message"]):
            if name not in rows: continue
            vals=sorted(x.strip() for x in ax.split(",") if x.strip())
            if name in maps: assert maps[name]==vals
            maps[name]=vals
    assert maps=={k:v["axioms"] for k,v in rows.items()}
    for name in ("AYL-independent-log.zip","AYL-independent.zip","AYL-publication.zip","AYL-sandbox.zip"):
        assert z.read(name)==(out/name).read_bytes(),name
    text=source.decode()
    patched=text
    for edit in f["edits"]:
        assert text.count(edit["old"])==1 and text.splitlines(keepends=True)[edit["span_line"]-1]==edit["old"]
        patched=patched.replace(edit["old"],edit["new"],1)
    patched=patched.encode()
    seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert seed==patched and blob(seed)==f["candidate_blob"] and sha(seed)==f["candidate_sha256"] and len(seed.splitlines())==f["candidate_lines"]
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYM_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(text))==11 and targets(text)==targets(seed.decode())
    assert re.findall(r"(?m)^import .+$|^#print axioms \S+$",text)==re.findall(r"(?m)^import .+$|^#print axioms \S+$",seed.decode())
receipt={"r1_digest":f["digest"],"source_sha256":sha(source),"source_blob":blob(source),"candidate_sha256":sha(seed),"candidate_blob":blob(seed),"protected":protected,"direct":direct,"dependency_obstructions":deps,"edits":f["edits"],"targets_preserved":11}
(out/"aym-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYM_R1_EXACT_TERMINAL_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
