#!/usr/bin/env python3
"""Re-evaluate R3 terminal evidence and replay one exact typed-composition edit."""
import hashlib, io, json, os, urllib.request, urllib.error, zipfile
from pathlib import Path
pack_path=Path(os.environ["PACK"])
pack=json.loads(pack_path.read_text())
prior=pack["codeai_repair"]["prior_mathematical_failure"]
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
assert job["run_id"]==prior["run"] and job["conclusion"]=="failure"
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
(out/"R3-original.zip").write_bytes(raw)
import re
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and len(z.namelist())==34
    for prev in ("R1-original.zip","R2-original.zip"):
        assert z.read(prev)==(out/prev).read_bytes()
    for prev in ("r1-repair-replay.json","r2-infrastructure-replay.json"):
        assert json.loads(z.read(prev))==json.loads((out/prev).read_text())
    assert z.read("fixed-head.txt").decode().strip()==prior["head"]
    old_pack=json.loads(z.read("fixed-pack.json"))
    assert old_pack==json.loads((pack_path.parent/"pack-r3.json").read_text())
    assert all(old_pack[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert old_pack["groups"][0]["declarations"]==pack["groups"][0]["declarations"]
    assert old_pack["codeai_repair"]=={k:v for k,v in pack["codeai_repair"].items() if k!="prior_mathematical_failure"}
    prefix="AYI/AYIR3A0/"
    old_candidate=z.read(prefix+"Candidate.lean")
    assert old_candidate==(pack_path.parent/"candidate-r3.lean.txt").read_bytes()
    cov=json.loads(z.read(prefix+"full-source-evaluation.json"))
    rec=json.loads(z.read(prefix+"receipt.json"))
    summary=json.loads(z.read("summary.json"))
    assert rec["full_source_evaluation"]==cov and rec["direct_called"] is False
    assert summary["mcp_calls"]==16 and not summary["winners"]
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,390] and cov["accounted_declarations"]==30
    assert cov["source_sha256"]==sha(old_candidate)==prior["candidate_sha256"]
    assert blob(old_candidate)==prior["candidate_blob"]
    for i in range(1,15):
        response=json.loads(z.read(prefix+"mcp-observation-"+str(i)+".json"))["result"]
        payload=json.loads(response["content"][0]["text"])
        assert payload==response["structuredContent"]["result"] and payload["partial"]==(i<14)
    assert payload["timed_out"] is False
    observed={}
    for item in payload["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",item["message"],flags=re.DOTALL)
        if m:
            assert m[1] not in observed
            observed[m[1]]=sorted(x.strip() for x in m[2].split(",") if x.strip())
    assert observed=={r["name"]:r["axioms"] for r in cov["rows"]} and set(observed)==set(pack["groups"][0]["declarations"])
    protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert len(protected)==22 and protected==pack["codeai_repair"]["prior_failure"]["protected"]
    assert json.loads(z.read("observed-axiom-preservation.json"))["axioms"]==protected
    bad=[r for r in cov["rows"] if r["status"]=="AXIOM_OBSTRUCTION"]
    assert len(bad)==8 and all("sorryAx" in r["axioms"] for r in bad)
    errors=cov["all_diagnostics"]
    assert len(errors)==1 and errors[0]["severity"]=="error" and errors[0]["line"]==prior["diagnostic_line"] and "timeout at `whnf`" in errors[0]["message"]
    assert any(r["name"]==prior["root"] and r["diagnostics"]==errors for r in bad)
    plan=json.loads(z.read("internal-repair/AYIR3A0/whole-source-repair-plan.json"))
    assert plan["rows"]==cov["rows"] and plan["classifications"][prior["root"]]=="direct"
    assert list(plan["classifications"].values()).count("dependency_obstruction")==7
assert len(old_candidate.splitlines())==prior["source_lines"]
old_text=old_candidate.decode()
assert old_text.count(prior["old"])==1
replayed=old_text.replace(prior["old"],prior["new"],1)
assert replayed.encode()==candidate and blob(candidate)==entry["blob"]==prior["new_blob"]
assert sha(candidate)==prior["new_sha256"] and len(candidate.splitlines())==prior["new_lines"]
def targets(s):
    return re.findall(r"(?m)^(?:theorem|def) p4Q2PZ37AYI_[\s\S]*?(?=\s*:=)",s)
assert len(targets(old_text))==30 and targets(replayed)==targets(old_text)
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",replayed)
receipt={"r3_digest":sha(raw),"old_blob":blob(old_candidate),"old_sha256":sha(old_candidate),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"protected":protected,"all_r3_axioms":observed,"source_scope":cov["observed_scope"],"direct_obstruction":prior["root"],"dependency_obstructions":7,"edit":{"old":prior["old"],"new":prior["new"]}}
(out/"r3-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYI_R3_ACTUAL_ZIP_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
