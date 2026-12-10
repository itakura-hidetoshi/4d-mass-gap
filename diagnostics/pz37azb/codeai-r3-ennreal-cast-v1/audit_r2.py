#!/usr/bin/env python3
"""Rebind actual AZA Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AZA_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert re.fullmatch(r"sha256:[0-9a-f]{64}",rt["artifact_digest"]) and 0<rt["artifact_bytes"]<=1048576
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res:
        return json.load(res)
def sha(x): return hashlib.sha256(x).hexdigest()
def blob(x): return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def archive(label,aid,size,digest,run,head,retain=True):
    assert re.fullmatch(r"[0-9a-f]{64}",digest) and type(size) is int and size>0
    a=read("/actions/artifacts/"+str(aid))
    assert a["size_in_bytes"]==size and a["digest"]=="sha256:"+digest and not a["expired"]
    assert a["workflow_run"]["id"]==run and a["workflow_run"]["head_sha"]==head
    try:
        urllib.request.build_opener(NoRedirect()).open(urllib.request.Request(root+"/actions/artifacts/"+str(aid)+"/zip",headers=headers),timeout=30)
        raise RuntimeError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as res:
        raw=res.read(size+1)
    assert len(raw)==size and sha(raw)==digest
    if retain: (out/label).write_bytes(raw)
    z=zipfile.ZipFile(io.BytesIO(raw))
    assert z.testzip() is None
    return z
def success(runid,jobid,head):
    run=read("/actions/runs/"+str(runid))
    assert run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="success"
    job=read("/actions/jobs/"+str(jobid))
    assert job["run_id"]==runid and job["status"]=="completed" and job["conclusion"]=="success"
# Replay both exact R2 candidates, actual CodeAI transition, and remaining proof repair.
from collections import Counter
f=cfg["failed_r2"]
run=read("/actions/runs/"+str(f["run"]))
job=read("/actions/jobs/"+str(f["job"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={x["name"]:x["conclusion"] for x in job["steps"]}
assert steps["Replay exact terminal AZB R1 failure and protect both established axiom sets"]=="success"
assert steps["Re-evaluate exact AZA Sandbox and independent artifacts"]=="success"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
assert steps["Preserve all candidate and cache evidence"]=="success"
a=f["compact"];b=f["full"]
with archive("AZB-R2-compact.zip",a["artifact"],a["bytes"],a["digest"],f["run"],f["head"]) as c, archive("AZB-R2-full.zip",b["artifact"],b["bytes"],b["digest"],f["run"],f["head"],retain=False) as z:
    index=json.loads(c.read("full-evidence-index.json"))
    assert sha(c.read("full-evidence-index.json"))==f["index_sha256"]
    included=[x for x in index if x["included"] is True]
    assert len(index)==f["full_index"] and len({x["path"] for x in index})==len(index)
    assert len(included)==f["compact_files"] and set(c.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    assert set(z.namelist())=={x["path"] for x in index}
    for item in index:
        data=z.read(item["path"])
        assert len(data)==item["bytes"] and sha(data)==item["sha256"],item["path"]
        if item["included"]: assert c.read(item["path"])==data
        elif item["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as inner: assert inner.testzip() is None
    assert c.read("fixed-head.txt").decode().strip()==f["head"]
    for path,key in [("fixed-pack.json","fixed_pack_sha256"),("aza-parent-replay.json","parent_replay_sha256"),("azb-r1-repair-replay.json","prior_r1_receipt_sha256"),("internal-transitions.json","transitions_sha256"),("observed-axiom-preservation.json","protected_sha256"),("internal-obstructions.json","obstructions_sha256"),("summary.json","summary_sha256")]:
        assert sha(c.read(path))==f[key],path
    prior1=json.loads(c.read("azb-r1-repair-replay.json"))
    assert prior1["terminal"] and prior1["target_contract_preserved"] and len(prior1["protected_axioms"])==2
    sources=[];old_protected=dict(prior1["protected_axioms"])
    for entry in f["candidates"]:
        cid=entry["cid"];pref="AZB/"+cid+"/"
        s=c.read(pref+"Candidate.lean")
        assert blob(s)==entry["blob"] and sha(s)==entry["sha256"] and len(s.splitlines())==230
        for path,key in [(pref+"full-source-evaluation.json","coverage"),(pref+"receipt.json","receipt"),(pref+"mcp-observation-1.json","response"),("internal-repair/"+cid+"/whole-source-repair-plan.json","plan")]:
            assert sha(c.read(path))==entry[key],path
        cov=json.loads(c.read(pref+"full-source-evaluation.json"))
        rec=json.loads(c.read(pref+"receipt.json"))
        plan=json.loads(c.read("internal-repair/"+cid+"/whole-source-repair-plan.json"))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,230] and cov["accounted_declarations"]==11 and cov["source_sha256"]==sha(s)
        assert rec["full_source_evaluation"]==cov and rec["mcp_called"] and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
        assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"]
        assert Counter(plan["classifications"].values())==entry["classes"]
        protected={r["name"]:r["axioms"] for r in cov["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
        assert plan["protected_axioms"]==protected and len(protected)==entry["classes"]["clean"]
        assert all(set(v)=={"Classical.choice","Quot.sound","propext"} for v in protected.values())
        assert all(protected.get(k)==v for k,v in old_protected.items())
        old_protected=protected
        assert sorted(d["line"] for d in cov["all_diagnostics"])==entry["diagnostic_lines"] and all(d["severity"]=="error" for d in cov["all_diagnostics"])
        assert any(d["line"]==116 and "(↑n + 1).toReal = ↑n + 1" in d["message"] for d in cov["all_diagnostics"])
        raw=json.loads(c.read(pref+"mcp-observation-1.json"))["result"]
        payload=json.loads(raw["content"][0]["text"])
        assert payload==raw["structuredContent"]["result"] and not payload["partial"] and not payload["timed_out"] and not payload["success"] and payload["still_elaborating_lines"] is None
        observed={k:sorted(x.strip() for x in v.split(",") if x.strip()) for item in payload["items"] if item["severity"]=="info" for k,v in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",item["message"])}
        assert observed=={r["name"]:r["axioms"] for r in cov["rows"] if r["axioms"] is not None}
        assert sorted(item["line"] for item in payload["items"] if item["severity"]!="info")==entry["diagnostic_lines"]
        sources.append(s.decode())
    a0,a1=sources
    transitions=json.loads(c.read("internal-transitions.json"))
    assert len(transitions)==2 and transitions[0]["candidate"]=="AZBR2A0" and transitions[1]["candidate"]=="AZBR2A1"
    tr=transitions[1]
    assert tr["origin"]=="diagnostic_structural_removal" and tr["old_text"]=="  rfl\n" and tr["new_text"]=="\n"
    assert tr["prior_sha256"]==f["candidates"][0]["sha256"] and tr["new_sha256"]==f["candidates"][1]["sha256"] and tr["new_blob"]==f["candidates"][1]["blob"]
    assert a0.count(tr["old_text"])==1 and a0.replace(tr["old_text"],tr["new_text"],1)==a1
    ip=f["internal_patch"]
    assert a0.count(ip["before"])==1 and a0.replace(ip["before"],ip["after"],1)==a1 and a1.count(ip["after"])==1
    assert a1.replace(ip["after"],ip["before"],1)==a0
    assert prior1["revised_sha256"]==sha(a0.encode()) and prior1["revised_blob"]==blob(a0.encode())
    protected_rec=json.loads(c.read("observed-axiom-preservation.json"))
    assert protected_rec["candidate"]=="AZBR2A1" and protected_rec["source_sha256"]==sha(a1.encode()) and protected_rec["axioms"]==old_protected
    assert len(old_protected)==7
    p=f["patch"]
    assert p["line"]==116 and a1.count(p["before"])==1
    revised=a1.replace(p["before"],p["after"],1)
    assert revised.count(p["after"])==1 and revised.replace(p["after"],p["before"],1)==a1
    candidate=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert candidate==revised.encode() and sha(candidate)==f["revised_sha256"] and blob(candidate)==f["revised_blob"] and len(candidate.splitlines())==f["revised_lines"]
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AZB_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(a0))==11 and targets(a0)==targets(a1)==targets(revised)
    scaff=lambda t: re.findall(r"(?m)^(?:import |#print axioms |set_option |open scoped ).*$",t)
    assert scaff(a0)==scaff(a1)==scaff(revised)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",revised)
    summary=json.loads(c.read("summary.json"))
    assert summary["head"]==f["head"] and summary["mcp_calls"]==2 and summary["mcp_client_starts"]==1 and not summary["winners"] and not summary["source_promoted"] and len(summary["records"])==2
    receipt={"head":f["head"],"terminal":True,"observations":2,"full_index_verified":len(index),"compact_files_verified":len(included),"revised_sha256":sha(candidate),"revised_blob":blob(candidate),"target_contract_preserved":True,"protected_axioms":old_protected,"source_sha256":sha(a1.encode()),"source_blob":blob(a1.encode()),"root_diagnostics":[116],"full_original_downloaded_in_this_run":True,"r1_receipt_sha256":f["prior_r1_receipt_sha256"]}
    (out/"azb-r2-repair-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("AZB_R2_TERMINAL_REPAIR_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
