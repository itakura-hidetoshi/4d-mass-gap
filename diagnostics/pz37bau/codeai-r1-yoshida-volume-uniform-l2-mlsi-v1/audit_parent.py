#!/usr/bin/env python3
"""Bind BAT parent actual archives, exact source, separate runner and published cache; retain all historical receipts."""
import hashlib,io,json,os,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_bytes())
cfg=pack["codeai_repair"]; pin=cfg["bat_parent"]; ci=cfg["baseline_ci"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
oldpath=Path("diagnostics/pz37bat/codeai-r1-yoshida-volume-uniform-mlsi-v1/")
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r: return json.load(r)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def raw_download(path,limit):
    req=urllib.request.Request(root+path,headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
        raise AssertionError("expected download redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as r: raw=r.read(limit+1)
    assert len(raw)<=limit
    return raw

def archive(a,run,head):
    d=read("/actions/artifacts/"+str(a["id"]))
    assert not d["expired"] and d["id"]==a["id"] and d["size_in_bytes"]==a["bytes"] and d["digest"]=="sha256:"+a["digest"]
    assert d["workflow_run"]["id"]==run and d["workflow_run"]["head_sha"]==head
    raw=raw_download("/actions/artifacts/"+str(a["id"])+"/zip",a["bytes"])
    assert len(raw)==a["bytes"] and sha(raw)==a["digest"]
    z=zipfile.ZipFile(io.BytesIO(raw)); ns=z.namelist()
    assert z.testzip() is None and len(ns)==len(set(ns))
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and chr(92) not in n for n in ns)
    return z
def exact_job(run,head,job,runner):
    r=read("/actions/runs/"+str(run)); j=read("/actions/jobs/"+str(job))
    assert r["head_sha"]==head and r["status"]=="completed" and r["conclusion"]=="success"
    assert j["run_id"]==run and j["runner_id"]==runner and j["status"]=="completed" and j["conclusion"]=="success"
    return j
saved=Path("diagnostics/pz37bat/r1-certification-20261213/bat-independent-byte-audit.json").read_bytes()
assert blob(saved)==pin["cert_blob"]
saved_cert=json.loads(saved)
assert saved_cert["head"]==pin["independent"]["head"] and saved_cert["test_merge"]==pin["independent"]["test_merge"]
assert saved_cert["tree"]==cfg["baseline_tree"] and saved_cert["math_tree"]==pack["baseline_mgap4d_tree"]
assert saved_cert["axioms"]==pin["axioms"] and saved_cert["merge_eligible"] is True
assert saved_cert["errors"]==saved_cert["warnings"]==saved_cert["sorryAx"]==0
i=pin["independent"]; pub=pin["publication"]
sj=exact_job(pin["run"],pin["head"],pin["job"],pin["runner_id"])
ij=exact_job(i["run"],i["head"],i["job"],i["runner_id"])
assert sj["runner_id"]!=ij["runner_id"] and pin["worker_id"]!=i["worker_id"]
for name in ("Replay exact BAR R1 infrastructure failure and bind unchanged candidate","Replay exact BAP parent and all 56 historical receipt archives","Replay exact BAQ R2 Lean failure and verify two-site repair","Replay exact BAQ R3 Lean failure and verify five-site repair","Replay exact BAQ Sandbox, independent leaf and canonical publication archives","Replay exact BAS R1 infrastructure failure and two-site repair","Replay exact BAR Sandbox, independent leaf and canonical publication archives","Replay exact BAS Sandbox, independent leaf and canonical publication archives","Verify exact full cache and no-build requested imports","Evaluate full source before any CodeAI repair; MCP first and direct Lean second","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in sj["steps"]),name
for name in ("Run changed Lean fast check","Prepare independently checked added-leaf delta","Publish certified added-leaf delta"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in ij["steps"]),name
slog=raw_download("/actions/jobs/"+str(pin["job"])+"/logs",32*1024*1024)
ilog=raw_download("/actions/jobs/"+str(i["job"])+"/logs",32*1024*1024)
assert b"CODEAI_INTERNAL_OBSERVATION" in slog and b"CERTIFIED_LEAF_DELTA" in ilog
rt=json.loads(os.environ["BAT_CACHE_RECEIPT"])
assert all(rt[k]==ci[k] for k in ("run_id","head_sha","job_id","conclusion","publication"))
assert rt["artifact_id"]==pub["id"] and rt["published_receipt_sha256"]==pub["published_sha256"] and rt["verified_receipt_sha256"]==pub["verified_sha256"]
source=Path(pin["source_path"]).read_bytes()
assert blob(source)==pin["source_blob"] and sha(source)==pin["source_sha256"] and source==(oldpath/"candidate.lean.txt").read_bytes()
for ref,parents in ((i["head"],[pin["prior_cache_receipt"]["head_sha"]]),(i["test_merge"],[pin["prior_cache_receipt"]["head_sha"],i["head"]]),(pack["baseline_commit"],[pin["prior_cache_receipt"]["head_sha"],i["head"]])):
    c=read("/git/commits/"+ref)
    assert c["sha"]==ref and c["tree"]["sha"]==cfg["baseline_tree"] and [p["sha"] for p in c["parents"]]==parents
with archive(pin["full"],pin["run"],pin["head"]) as f, archive(pin["compact"],pin["run"],pin["head"]) as c, archive(i["artifact"],i["run"],i["head"]) as d, archive(i["log"],i["run"],i["head"]) as l, archive(pub,ci["run_id"],pack["baseline_commit"]) as z:
    idxraw=c.read("full-evidence-index.json"); assert sha(idxraw)==pin["index_sha256"]
    idx=json.loads(idxraw)
    assert len(idx)==84 and len(c.namelist())==85 and set(f.namelist())=={r["path"] for r in idx}
    assert set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in idx:
        b=f.read(r["path"]); assert r["included"] and len(b)==r["bytes"] and sha(b)==r["sha256"] and c.read(r["path"])==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    oldpack=f.read("fixed-pack.json")
    assert oldpack==(oldpath/"pack-r1.json").read_bytes() and blob(oldpack)==pin["pack_blob"] and sha(oldpack)==pin["pack_sha256"]
    assert json.loads(f.read("baseline-cache-receipt.json"))["runtime"]==pin["prior_cache_receipt"]
    assert f.read("GREEN/BAT.lean")==source==f.read("BAT/BATR1A0/Candidate.lean")
    recraw=f.read("GREEN/receipt.json"); assert sha(recraw)==pin["green_receipt_sha256"]
    rec=json.loads(recraw)
    assert rec["source_head"]==pin["head"] and rec["sha256"]==pin["source_sha256"] and rec["blob"]==pin["source_blob"]
    assert rec["gate_order"]==["real_lean_mcp","direct_lean","output"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS" and rec["exit_code"]==0
    for key in ("full_source_evaluation","direct_full_source_evaluation"):
        cv=rec[key]
        assert cv["complete"] and cv["terminal"] and not cv["all_diagnostics"] and cv["accounted_declarations"]==3
        assert {row["name"]:row["axioms"] for row in cv["rows"]}==pin["axioms"]
    assert sha(f.read("BAT/BATR1A0/direct.log"))==rec["direct_log_sha256"]==pin["direct_log_sha256"]
    hist=pin["historical_receipts"]
    assert len(hist)==67
    for n,h in hist.items():
        assert sha(f.read(n))==h and (out/n).read_bytes()==f.read(n)
    iraw=d.read("receipt.json"); assert sha(iraw)==i["receipt_sha256"]
    ir=json.loads(iraw)
    assert ir["base"]==pin["prior_cache_receipt"]["head_sha"] and ir["head"]==i["head"] and ir["test_merge"]==i["test_merge"] and ir["run_id"]==i["run"] and ir["pr"]==7784
    assert ir["binding"]["tree"]==cfg["baseline_tree"] and ir["binding"]["math_tree"]==pack["baseline_mgap4d_tree"] and ir["audit"]==pin["axioms"]
    assert len(ir["files"])==8 and set(d.namelist())=={"receipt.json"}|{"delta/"+r["path"] for r in ir["files"]}
    for r in ir["files"]:
        b=d.read("delta/"+r["path"]); assert len(b)==r["size"] and sha(b)==r["sha256"]
    oleans=[r for r in ir["files"] if r["path"].endswith("PZ37BAT.olean")]
    assert len(oleans)==1 and oleans[0]["size"]==ci["expected_olean_bytes"] and oleans[0]["sha256"]==ci["expected_olean_sha256"]
    assert l.namelist()==["lean-fast.log"] and sha(l.read("lean-fast.log"))==i["log_sha256"]
    assert set(z.namelist())=={"verified-receipt.json","published-receipt.json"}
    vr=z.read("verified-receipt.json"); pr=z.read("published-receipt.json")
    assert sha(vr)==pub["verified_sha256"] and sha(pr)==pub["published_sha256"]
    v=json.loads(vr); q=json.loads(pr)
    assert all(q[k]==x for k,x in v.items()) and all(v[k]==x for k,x in ir.items())
    assert q["merged_commit"]==pack["baseline_commit"] and q["cache_validation"]=="exact_no_build_imports_success"
    assert q["artifact_id"]==i["artifact"]["id"] and q["artifact_digest"]=="sha256:"+i["artifact"]["digest"] and q["independent_job_id"]==i["job"]
    result={"schema":"BAT_PARENT_REPLAY_V1","canonical":pack["baseline_commit"],"source_blob":pin["source_blob"],"source_sha256":pin["source_sha256"],"sandbox_verified":True,"independent_verified":True,"publication_verified":True,"historical_actual_archives_rechecked":True,"historical_receipts":hist,"sandbox_runner_id":sj["runner_id"],"independent_runner_id":ij["runner_id"],"full_files":len(idx),"compact_files":len(c.namelist()),"delta_files":len(ir["files"]),"axioms":ir["audit"],"sandbox_log_sha256":sha(slog),"independent_job_log_sha256":sha(ilog)}
    (out/"bat-parent-replay.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    print("BAT_PARENT_AND_EXACT_HISTORICAL_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
