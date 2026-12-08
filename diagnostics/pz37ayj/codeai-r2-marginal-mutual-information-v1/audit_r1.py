#!/usr/bin/env python3
"""Replay only the two root-cause edits from actual AYJ R1 terminal evidence."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack_path=Path(os.environ["PACK"])
pack=json.loads(pack_path.read_text())
prior=pack["codeai_repair"]["prior_failure"]
entry=pack["groups"][0]["candidates"][0]
candidate=Path(entry["path"]).read_bytes()
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
run=read("/actions/runs/"+str(prior["run"]))
assert run["head_sha"]==prior["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=read("/actions/jobs/"+str(prior["job"]))
assert job["run_id"]==prior["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert steps["Re-evaluate exact AYI Sandbox and independent artifacts"]=="success"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
assert steps["Preserve all candidate and cache evidence"]=="success"
art=read("/actions/artifacts/"+str(prior["artifact"]))
assert art["workflow_run"]["id"]==prior["run"] and art["workflow_run"]["head_sha"]==prior["head"]
assert art["size_in_bytes"]==prior["bytes"] and art["digest"]=="sha256:"+prior["digest"] and not art["expired"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
try:
    urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(prior["artifact"])+"/zip",headers=headers),timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://")
with urllib.request.urlopen(location,timeout=60) as res:
    raw=res.read(prior["bytes"]+1)
assert len(raw)==prior["bytes"] and sha(raw)==prior["digest"]
(out/"AYJ-R1-original.zip").write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and len(z.namelist())==21
    for filename in ("AYI-independent.zip","AYI-publication.zip","AYI-independent-log.zip","AYI-sandbox.zip"):
        data=z.read(filename)
        assert data==(out/filename).read_bytes()
        with zipfile.ZipFile(io.BytesIO(data)) as q: assert q.testzip() is None
    assert json.loads(z.read("ayi-parent-replay.json"))==json.loads((out/"ayi-parent-replay.json").read_text())
    assert z.read("fixed-head.txt").decode().strip()==prior["head"]
    old_pack=json.loads(z.read("fixed-pack.json"))
    assert old_pack==json.loads((pack_path.parent/"pack-r1.json").read_text())
    for key in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"):
        assert old_pack[key]==pack[key]
    assert old_pack["codeai_repair"]=={k:v for k,v in pack["codeai_repair"].items() if k!="prior_failure"}
    assert old_pack["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    prefix="AYJ/AYJR1A0/"
    old=z.read(prefix+"Candidate.lean")
    assert old==(pack_path.parent/"candidate-r1.lean.txt").read_bytes()
    assert sha(old)==prior["source_sha256"] and blob(old)==prior["source_blob"] and len(old.splitlines())==425
    cov=json.loads(z.read(prefix+"full-source-evaluation.json"))
    rec=json.loads(z.read(prefix+"receipt.json"))
    summary=json.loads(z.read("summary.json"))
    assert rec["full_source_evaluation"]==cov and rec["direct_called"] is False and rec["mcp_called"] is True and rec["mcp_gate"]=="HOLD"
    assert summary["mcp_calls"]==1 and not summary["winners"]
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,425] and cov["accounted_declarations"]==34
    assert cov["source_sha256"]==sha(old)
    response=json.loads(z.read(prefix+"mcp-observation-1.json"))["result"]
    payload=json.loads(response["content"][0]["text"])
    assert payload==response["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"]
    observed={}
    pattern=r"'([^']+)' depends on axioms: \[([^\]]*)\]"
    for item in payload["items"]:
        for name,values in re.findall(pattern,item["message"]):
            assert name not in observed
            observed[name]=sorted(x.strip() for x in values.split(",") if x.strip())
    assert observed=={r["name"]:r["axioms"] for r in cov["rows"]} and set(observed)==set(pack["groups"][0]["declarations"])
    protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert len(protected)==prior["protected_count"]==26 and all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in protected.values())
    assert json.loads(z.read("observed-axiom-preservation.json"))["axioms"]==protected
    plan=json.loads(z.read("internal-repair/AYJR1A0/whole-source-repair-plan.json"))
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"]
    classes=plan["classifications"]
    assert set(classes)==set(observed)
    assert list(classes.values()).count("dependency_obstruction")==prior["dependency_count"]==6
    assert list(classes.values()).count("direct")==2 and list(classes.values()).count("clean")==26
    assert len(cov["all_diagnostics"])==2
    assert all("sorryAx" in r["axioms"] for r in cov["rows"] if r["name"] not in protected)
replayed=old.decode()
for edit in prior["edits"]:
    assert classes[edit["declaration"]]=="direct"
    row=next(r for r in cov["rows"] if r["name"]==edit["declaration"])
    assert any(d["severity"]=="error" and d["line"]==edit["line"] and "rewrite" in d["message"] and "Did not find an occurrence" in d["message"] for d in row["diagnostics"])
    assert replayed.count(edit["old"])==1
    replayed=replayed.replace(edit["old"],edit["new"],1)
assert replayed.encode()==candidate and blob(candidate)==entry["blob"]==prior["candidate_blob"]
assert sha(candidate)==prior["candidate_sha256"] and len(candidate.splitlines())==prior["candidate_lines"]==427
def targets(s): return re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYJ_[\s\S]*?(?=\s*:=)",s)
assert len(targets(replayed))==34 and targets(replayed)==targets(old.decode())
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",replayed)
receipt={"r1_digest":sha(raw),"source_blob":blob(old),"source_sha256":sha(old),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"protected":protected,"all_r1_axioms":observed,"source_scope":cov["observed_scope"],"classifications":classes,"edits":prior["edits"]}
(out/"ayj-r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYJ_R1_ACTUAL_ZIP_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
