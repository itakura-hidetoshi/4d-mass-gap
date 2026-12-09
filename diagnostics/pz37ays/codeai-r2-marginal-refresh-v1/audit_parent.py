#!/usr/bin/env python3
"""Rebind actual AYR Sandbox, independent delta and canonical relay receipts without rerunning the parent."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]
parent=cfg["parent_sandbox"]
ci=cfg["baseline_ci"]
rt=json.loads(os.environ["AYR_CACHE_RECEIPT"])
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
success(parent["run"],parent["job"],parent["head"])
success(ci["independent_run"],ci["independent_job"],ci["formal_head"])
success(ci["run_id"],ci["job_id"],ci["head_sha"])

with archive("AYR-sandbox-compact.zip",parent["artifact"],parent["bytes"],parent["digest"],parent["run"],parent["head"]) as s, \
    archive("AYR-independent.zip",ci["independent_artifact"],702534,ci["independent_digest"].split(":")[1],ci["independent_run"],ci["formal_head"]) as d, \
    archive("AYR-publication.zip",rt["artifact_id"],rt["artifact_bytes"],rt["artifact_digest"].split(":")[1],ci["run_id"],ci["head_sha"]) as p, \
    archive("AYR-independent-log.zip",16252298645,208536,"0a3b9f5d085de9522a9b113b0589a36e115edbcc88fd5ef5c99d9dc86ef059ed",ci["independent_run"],ci["formal_head"]) as log:
    pub=json.loads(p.read("published-receipt.json"))
    verified=json.loads(p.read("verified-receipt.json"))
    assert sha(p.read("published-receipt.json"))==rt["published_receipt_sha256"]
    assert sha(p.read("verified-receipt.json"))==rt["verified_receipt_sha256"]
    assert all(pub[k]==v for k,v in verified.items())
    assert pub["cache_validation"]=="exact_no_build_imports_success" and pub["merged_commit"]==pack["baseline_commit"]
    assert pub["binding"]["tree"]==cfg["baseline_tree"] and pub["binding"]["math_tree"]==pack["baseline_mgap4d_tree"]
    assert pub["pr"]==7618 and pub["head"]==ci["formal_head"] and pub["test_merge"]==ci["test_merge"]
    independent=json.loads(d.read("receipt.json"))
    assert sha(d.read("receipt.json"))=="01e59658abc8f9d8e95cdf9fa1376660b27408bd6c278573e2de542a511d3806"
    assert all(pub[k]==v for k,v in independent.items())
    assert independent["run_id"]==ci["independent_run"] and independent["head"]==ci["formal_head"]
    assert len(independent["files"])==8
    assert set(d.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in independent["files"]}
    for f in independent["files"]:
        data=d.read("delta/"+f["path"])
        assert len(data)==f["size"] and sha(data)==f["sha256"]
    compiled=d.read("delta/lib/lean/"+pack["imports"][0].replace(".","/")+".olean")
    assert len(compiled)==ci["expected_olean_bytes"] and sha(compiled)==ci["expected_olean_sha256"]
    green=s.read("GREEN/AYR.lean")
    src=Path(pack["imports"][0].replace(".","/")+".lean").read_bytes()
    pref="AYR/AYRR3A0/"
    assert src==green==s.read(pref+"Candidate.lean")
    assert sha(src)==parent["source_sha256"] and blob(src)==parent["source_blob"]
    assert sha(s.read("GREEN/receipt.json"))==parent["receipt_sha256"]
    rec=json.loads(s.read("GREEN/receipt.json"))
    assert s.read("fixed-head.txt").decode().strip()==parent["head"]
    assert rec["source_head"]==parent["head"] and rec["sha256"]==sha(src)
    assert rec["gate_order"]==["real_lean_mcp","direct_lean","output"]
    assert rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS" and rec["exit_code"]==0
    assert rec["mcp_called"] and rec["direct_called"]
    audit=independent["audit"]
    assert len(audit)==10 and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in audit.values())
    assert set(audit)==set(re.findall(r"(?m)^#print axioms (\S+)$",src.decode()))
    for key in ("mcp_audit","direct_audit"):
        assert rec[key]["axioms"]==audit and not rec[key]["sorryAx"] and rec[key]["error_count"]==rec[key]["warning_count"]==0
    for key in ("full-source-evaluation.json","direct-full-source-evaluation.json"):
        cov=json.loads(s.read(pref+key))
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,370] and cov["accounted_declarations"]==10 and not cov["all_diagnostics"]
        assert {r["name"]:r["axioms"] for r in cov["rows"]}==audit
    raw=json.loads(s.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and payload["success"] and not payload["partial"] and not payload["timed_out"]
    assert all(x["severity"]=="info" for x in payload["items"])
    pattern=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    def collect(matches):
        result={}
        for name,axioms in matches:
            if name not in audit: continue
            vals=sorted(x.strip() for x in axioms.split(",") if x.strip())
            if name in result: assert result[name]==vals
            result[name]=vals
        return result
    assert collect(m for item in payload["items"] for m in re.findall(pattern,item["message"]))==audit
    assert collect(re.findall(pattern,s.read(pref+"direct.log").decode()))==audit
    assert collect(re.findall(pattern,log.read("lean-fast.log").decode()))==audit
    # Verify the entire fixed parent archive in this runner, without recursively retaining it.
    index=json.loads(s.read("full-evidence-index.json"))
    assert len(index)==28 and len({x["path"] for x in index})==28
    included=[x for x in index if x["included"] is True]
    assert len(included)==22 and set(s.namelist())=={"full-evidence-index.json"}|{x["path"] for x in included}
    full=parent["full_original"]
    with archive("AYR-sandbox-full.zip",full["artifact"],full["bytes"],full["digest"],parent["run"],parent["head"],retain=False) as original:
        assert set(original.namelist())=={x["path"] for x in index}
        for f in index:
            data=original.read(f["path"])
            assert len(data)==f["bytes"] and sha(data)==f["sha256"],f["path"]
            if f["included"]: assert s.read(f["path"])==data
            elif f["path"].endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    for name,count in (("ayr-r1-repair-replay.json",3),("ayr-r2-repair-replay.json",10)):
        replay=json.loads(s.read(name))
        assert replay["full_source_terminal"] and len(replay["protected_axioms"])==count
        assert all(audit[k]==v for k,v in replay["protected_axioms"].items())

receipt={"sandbox_digest":parent["digest"],"source_blob":blob(src),"source_sha256":sha(src),"independent_digest":ci["independent_digest"],"axiom_count":len(audit),"verified_files":len(independent["files"]),"parent_axioms":audit,"canonical":pack["baseline_commit"],"compact_files_verified":len(included),"full_original":full,"full_original_downloaded_in_this_run":True,"full_index_verified":len(index),"full_original_repeated_in_output":False}
(out/"ayr-parent-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
print("AYS_PARENT_ACTUAL_COMPACT_EVIDENCE_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)

# Replay the complete fixed failed AYS R1 observation and reproduce the typed proof edit.
f=cfg["failed_r1"]
run=read("/actions/runs/"+str(f["run"]))
job=read("/actions/jobs/"+str(f["job"]))
assert run["head_sha"]==f["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==f["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
with archive("AYS-R1-full.zip",f["full_artifact"],f["full_bytes"],f["full_digest"],f["run"],f["head"],retain=False) as original, archive("AYS-R1-compact.zip",f["compact_artifact"],f["compact_bytes"],f["compact_digest"],f["run"],f["head"]) as compact:
    idx=json.loads(compact.read("full-evidence-index.json"))
    assert len(idx)==21 and len({i["path"] for i in idx})==21
    assert set(original.namelist())=={i["path"] for i in idx}
    included=[i for i in idx if i["included"] is True]
    assert len(included)==17 and set(compact.namelist())=={"full-evidence-index.json"}|{i["path"] for i in included}
    for i in idx:
        data=original.read(i["path"])
        assert len(data)==i["bytes"] and sha(data)==i["sha256"],i["path"]
        if i["included"]: assert compact.read(i["path"])==data
        elif i["path"].endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as nested: assert nested.testzip() is None
    assert original.read("fixed-head.txt").decode().strip()==f["head"]
    assert sha(original.read("fixed-pack.json"))==f["fixed_pack_sha256"]
    for path,digest in f["file_hashes"].items(): assert sha(original.read(path))==digest,path
    pref="AYS/AYSR1A0/"
    old=original.read(pref+"Candidate.lean")
    assert blob(old)==f["source_blob"] and sha(old)==f["source_sha256"] and len(old.splitlines())==319
    cov=json.loads(original.read(pref+"full-source-evaluation.json"))
    rec=json.loads(original.read(pref+"receipt.json"))
    plan=json.loads(original.read("internal-repair/AYSR1A0/whole-source-repair-plan.json"))
    assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,319] and cov["accounted_declarations"]==15
    assert cov["source_sha256"]==f["source_sha256"] and rec["source_head"]==f["head"] and rec["sha256"]==f["source_sha256"]
    assert rec["full_source_evaluation"]==cov and rec["gate_order"]==["real_lean_mcp"] and rec["mcp_called"] and not rec["direct_called"] and rec["mcp_gate"]=="HOLD"
    assert plan["rows"]==cov["rows"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["source_sha256"]==f["source_sha256"] and plan["scope"]==[1,319]
    assert sorted(plan["classifications"].values())==sorted(["clean"]*12+["direct"]+["dependency_obstruction"]*2)
    assert plan["classifications"]["MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_scalar_refresh_loss"]=="direct"
    diag=cov["all_diagnostics"]
    assert sorted(d["line"] for d in diag)==f["diagnostic_lines"] and all(d["severity"]=="error" for d in diag)
    assert any("@And.right t" in d["message"] for d in diag)
    raw=json.loads(original.read(pref+"mcp-observation-1.json"))["result"]
    payload=json.loads(raw["content"][0]["text"])
    assert payload==raw["structuredContent"]["result"] and not payload["success"] and not payload["partial"] and not payload["timed_out"]
    assert sorted((d["line"],d["severity"],d["message"]) for d in payload["items"] if d["severity"] in ("error","warning"))==sorted((d["line"],d["severity"],d["message"]) for d in diag)
    protected=json.loads(original.read("observed-axiom-preservation.json"))["axioms"]
    assert set(protected)==set(f["protected_names"]) and len(protected)==12
    assert protected=={row["name"]:row["axioms"] for row in cov["rows"] if row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
    assert plan["protected_axioms"]==protected and all(set(x)=={"Classical.choice","Quot.sound","propext"} for x in protected.values())
    observed_axioms={}
    for item in payload["items"]:
        if item["severity"]=="info":
            for name,axioms in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",item["message"]):
                if name in {row["name"] for row in cov["rows"]}:
                    current=sorted(x.strip() for x in axioms.split(",") if x.strip())
                    if name in observed_axioms: assert current==observed_axioms[name]
                    observed_axioms[name]=current
    assert observed_axioms=={row["name"]:row["axioms"] for row in cov["rows"]}
    e=f["patch"]
    assert e["diagnostic_lines"]==f["diagnostic_lines"]
    lines=old.decode().splitlines(keepends=True)
    assert "".join(lines[e["start"]-1:e["end"]])==e["before"] and old.decode().count(e["before"])==1
    lines[e["start"]-1:e["end"]]=e["after"].splitlines(keepends=True)
    revised="".join(lines).encode()
    seed=Path(pack["groups"][0]["candidates"][0]["path"]).read_bytes()
    assert revised==seed and blob(seed)==f["revised_blob"] and sha(seed)==f["revised_sha256"] and len(seed.splitlines())==f["revised_lines"]
    targets=lambda t: re.findall(r"(?m)^(?:def|theorem) p4Q2PZ37AYS_[\s\S]*?(?=\s*:=)",t)
    assert len(targets(old.decode()))==15 and targets(old.decode())==targets(seed.decode())
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",seed.decode())
    result={"failed_head":f["head"],"failed_run":f["run"],"failed_artifact":f["full_artifact"],"full_archive_sha256":f["full_digest"],"compact_archive_sha256":f["compact_digest"],"full_archive_crc":"PASS","compact_archive_crc":"PASS","full_index_verified":21,"compact_index_verified":17,"full_source_terminal":True,"old_sha256":sha(old),"revised_sha256":sha(seed),"revised_blob":blob(seed),"protected_axioms":protected,"classifications":plan["classifications"],"diagnostics":diag,"patch":e,"target_contract_preserved":True,"full_original_repeated_in_output":False}
    (out/"ays-r1-repair-replay.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print("AYS_R1_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps({k:v for k,v in result.items() if k not in ("patch","diagnostics")},sort_keys=True),flush=True)
