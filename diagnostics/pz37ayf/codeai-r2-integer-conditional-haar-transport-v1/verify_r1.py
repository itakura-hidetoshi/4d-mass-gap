#!/usr/bin/env python3
"""Replay the full terminal R1 evidence and the two bounded R2 edits."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
from collections import Counter
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
pack=json.loads(Path(os.environ["PACK"]).read_text())
p=pack["prior_terminal"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def get(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
run=get("/actions/runs/"+str(p["run"]))
assert run["id"]==p["run"] and run["head_sha"]==p["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=next(j for j in get("/actions/runs/"+str(p["run"])+"/jobs")["jobs"] if j["id"]==p["job"])
assert job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
assert steps["Preserve all candidate and cache evidence"]=="success"
art=get("/actions/artifacts/"+str(p["artifact"]))
assert art["id"]==p["artifact"] and art["workflow_run"]["id"]==p["run"] and art["workflow_run"]["head_sha"]==p["head"]
assert art["size_in_bytes"]==p["zip_bytes"] and art["digest"]=="sha256:"+p["zip_sha256"] and not art["expired"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
req=urllib.request.Request(root+"/actions/artifacts/"+str(p["artifact"])+"/zip",headers=headers)
try:
    urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://") and 0<p["zip_bytes"]<=10000000
with urllib.request.urlopen(location,timeout=60) as r:
    raw=r.read(p["zip_bytes"]+1)
assert len(raw)==p["zip_bytes"] and sha(raw)==p["zip_sha256"]
(out/"prior-r1.zip").write_bytes(raw)
prefix="AYF/AYFR1A0/"
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and len(z.namelist())==p["entries"] and len(set(z.namelist()))==p["entries"]
    def read(name,key):
        b=z.read(name);assert sha(b)==p[key],name
        return json.loads(b)
    source=z.read(prefix+"Candidate.lean")
    assert blob(source)==p["source_blob"] and sha(source)==p["source_sha256"] and len(source.splitlines())==p["source_lines"]
    assert z.read("fixed-head.txt").decode().strip()==p["head"]
    oldpack=read("fixed-pack.json","pack_sha256")
    compare=json.loads(json.dumps(pack));del compare["prior_terminal"]
    compare["groups"][0]["candidates"]=oldpack["groups"][0]["candidates"]
    assert compare==oldpack
    decl=pack["groups"][0]["declarations"]
    assert len(decl)==22
    envelope=read(prefix+"mcp-observation-1.json","raw_mcp_sha256")
    cov=read(prefix+"full-source-evaluation.json","coverage_sha256")
    rec=read(prefix+"receipt.json","receipt_sha256")
    plan=read("internal-repair/AYFR1A0/whole-source-repair-plan.json","plan_sha256")
    summary=read("summary.json","summary_sha256")
    parent=read("baseline-cache-receipt.json","baseline_receipt_sha256")
    assert parent["runtime"]["head_sha"]==pack["baseline_commit"]
    result=envelope["result"]
    body=json.loads(result["content"][0]["text"])
    assert body==result["structuredContent"]["result"] and result["isError"] is False
    assert body["partial"] is False and body["timed_out"] is False and body["success"] is False and body["still_elaborating_lines"] in (None,[]) and body["failed_dependencies"]==[]
    maps={}
    for item in body["items"]:
        for name,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",item["message"]):
            assert name not in maps
            maps[name]=sorted({x.strip() for x in ax.split(",") if x.strip()})
    assert set(maps)==set(decl) and maps=={r["name"]:r["axioms"] for r in cov["rows"]}
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,p["source_lines"]] and cov["accounted_declarations"]==22 and cov["source_sha256"]==sha(source)
    assert rec["full_source_evaluation"]==cov and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False
    assert summary["records"]==[rec] and summary["winners"]=={} and summary["head"]==p["head"]
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["source_sha256"]==sha(source)
    diagnostics=[dict(x,origin="real_lean_mcp") for x in body["items"] if x["severity"] in ("error","warning")]
    assert diagnostics==cov["all_diagnostics"] and [[d["line"],d["severity"]] for d in diagnostics]==p["diagnostics"]
    assert len(diagnostics)==2 and all("rewrite" in d["message"] for d in diagnostics)
    assert "f U" in diagnostics[0]["message"] and "IAv D (f * IW beta D)" in diagnostics[1]["message"]
    obs=read("internal-obstructions.json","obstructions_sha256")
    goal=read("internal-repair/AYFR1A0/line-236/goal.json","goal_sha256")
    assert any(x["stage"]=="repair_obstruction" and "mcp_timeout" in x["reason"] for x in obs)
    assert any(x["stage"]=="requires_typed_or_multiline_structural_repair" for x in obs)
    assert isinstance(goal,dict) and summary["mcp_calls"]==3
    classes=plan["classifications"]
    assert Counter(classes.values())=={"clean":p["clean"],"direct":1,"dependency_obstruction":p["dependent"]}
    assert sorted(k.split("p4Q2PZ37AYF_")[-1] for k,v in classes.items() if v=="direct")==p["direct"]
    assert sorted(k.split("p4Q2PZ37AYF_")[-1] for k,v in classes.items() if v=="dependency_obstruction")==p["dependent_names"]
    protected={k:v for k,v in maps.items() if classes[k]=="clean"}
    assert len(protected)==20 and protected==plan["protected_axioms"] and all(set(a)<={"Classical.choice","Quot.sound","propext"} for a in protected.values())
    assert all("sorryAx" in maps[k] for k in decl if classes[k]!="clean")
    patched=source
    for edit in p["edits"]:
        old=edit["old"].encode();new=edit["new"].encode()
        assert patched.count(old)==1
        patched=patched.replace(old,new,1)
    entry=pack["groups"][0]["candidates"][0]
    assert patched==Path(entry["path"]).read_bytes() and blob(patched)==entry["blob"]==p["new_blob"]
    assert len(patched.splitlines())==p["new_lines"] and sha(patched)==p["new_sha256"]
    evidence={"status":"SUCCESS","prior_run":p["run"],"prior_job":p["job"],"prior_artifact":p["artifact"],"prior_zip_sha256":sha(raw),"prior_source_sha256":sha(source),"new_sha256":sha(patched),"new_blob":blob(patched),"full_source_scope":cov["observed_scope"],"classifications":classes,"protected_axioms":protected,"raw_axiom_maps":maps,"edits":p["edits"]}
    (out/"prior-r1-terminal.json").write_text(json.dumps(evidence,sort_keys=True,indent=2)+"\n")
    (out/"prior-r1-candidate.lean.txt").write_bytes(source)
print("AYF_R1_TERMINAL_REPAIR_BINDING_SUCCESS: 22/22 raw maps, 20 protected, 1 direct, 1 dependent; two exact edits",flush=True)
