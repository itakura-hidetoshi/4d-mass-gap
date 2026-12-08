#!/usr/bin/env python3
"""Re-read immutable R1 ZIP, classify every declaration, replay exactly two edits."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack_path=Path(os.environ["PACK"])
pack=json.loads(pack_path.read_text())
prior=json.loads((pack_path.parent/"r1-repair.json").read_text())
entry=pack["groups"][0]["candidates"][0]
candidate=(pack_path.parent/"candidate-r3.lean.txt").read_bytes()
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(exist_ok=True)
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
run=read("/actions/runs/"+str(prior["run"]))
assert run["head_sha"]==prior["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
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
(out/"R1-original.zip").write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None
    prefix="AYI/AYIR1A0/"
    original=z.read(prefix+"Candidate.lean")
    cov=json.loads(z.read(prefix+"full-source-evaluation.json"))
    response=json.loads(z.read(prefix+"mcp-observation-"+str(prior["terminal_observation"])+".json"))["result"]
    payload=json.loads(response["content"][0]["text"])
    assert payload==response["structuredContent"]["result"] and payload["partial"] is False and payload["timed_out"] is False
    observed={}
    for item in payload["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",item["message"],re.S)
        if m: observed[m[1]]=sorted(x.strip() for x in m[2].split(","))
        else:
            empty=re.fullmatch(r"'([^']+)' does not depend on any axioms",item["message"])
            if empty: observed[empty[1]]=[]
    assert observed=={r["name"]:r["axioms"] for r in cov["rows"]} and set(observed)==set(pack["groups"][0]["declarations"])
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,382] and cov["source_sha256"]==sha(original)
    historical=json.loads(z.read("observed-axiom-preservation.json"))["axioms"]
    excluded=prior["excluded_error_empty_axioms"]
    assert len(historical)==23 and historical[excluded]==[] and observed[excluded]==[]
    row=next(r for r in cov["rows"] if r["name"]==excluded)
    assert any(d["severity"]=="error" and "timeout" in d["message"] for d in row["diagnostics"])
    protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"] in ("AXIOM_OBSERVED_STANDARD_ONLY","DIAGNOSTIC_PRESENT") and r["axioms"] is not None and set(r["axioms"])<={"Classical.choice","Quot.sound","propext"} and not any(d["severity"]=="error" for d in r["diagnostics"])}
    assert len(protected)==22 and protected==prior["protected"]=={k:v for k,v in historical.items() if k!=excluded}
    assert set(observed)==set(pack["groups"][0]["declarations"])
    for i in range(1,prior["terminal_observation"]):
        partial=json.loads(z.read(prefix+"mcp-observation-"+str(i)+".json"))["result"]
        parsed=json.loads(partial["content"][0]["text"])
        assert parsed==partial["structuredContent"]["result"] and parsed["partial"] is True
    assert json.loads(z.read(prefix+"receipt.json"))["full_source_evaluation"]==cov
    assert json.loads(z.read("internal-repair/AYIR1A0/whole-source-repair-plan.json"))["classifications"].values()
assert sha(original)==prior["source_sha256"] and blob(original)==prior["source_blob"] and len(original.splitlines())==prior["source_lines"]
replayed=original.decode()
for edit in prior["edits"]:
    assert any(d["line"]==edit["diagnostic_line"] and d["severity"] in ("error","warning") for d in cov["all_diagnostics"])
    assert replayed.count(edit["old"])==1
    replayed=replayed.replace(edit["old"],edit["new"],1)
assert replayed.encode()==candidate and blob(candidate)==entry["blob"]
assert len(candidate.splitlines())==390 and sha(candidate)==prior["candidate_sha256"]
def targets(s): return [m.group(0).strip() for m in re.finditer(r"^(?:def|theorem) (p4Q2PZ37AYI_\w+)[\s\S]*?(?=:= by|:=\n)",s,re.M)]
assert len(targets(replayed))==30 and targets(replayed)==targets(original.decode())
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",replayed)
receipt={"r1_digest":sha(raw),"prior_source_sha256":sha(original),"candidate_blob":blob(candidate),"candidate_sha256":sha(candidate),"protected":protected,"all_r1_axioms":observed,"edits":prior["edits"],"source_scope":cov["observed_scope"],"historical_protected":historical,"excluded_error_empty_axioms":excluded}
(out/"r1-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYI_R1_ACTUAL_ZIP_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
