#!/usr/bin/env python3
"""Bind exact warning-only R3 evidence and one-tactic deletion, never promote prior failure."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]; pin=cfg["bap_r3_warning"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
prefix="BAP/BAPR3A0/"
std=["Classical.choice","Quot.sound","propext"]
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r: return json.load(r)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def archive(a):
    d=read("/actions/artifacts/"+str(a["id"]))
    assert not d["expired"] and d["id"]==a["id"] and d["size_in_bytes"]==a["bytes"] and d["digest"]=="sha256:"+a["digest"]
    assert d["workflow_run"]["id"]==pin["run"] and d["workflow_run"]["head_sha"]==pin["head"]
    req=urllib.request.Request(root+"/actions/artifacts/"+str(a["id"])+"/zip",headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
        raise AssertionError("expected archive redirect")
    except urllib.error.HTTPError as e:
        assert e.code in (301,302,303,307,308)
        location=e.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=60) as r: raw=r.read(a["bytes"]+1)
    assert len(raw)==a["bytes"] and sha(raw)==a["digest"]
    z=zipfile.ZipFile(io.BytesIO(raw)); ns=z.namelist()
    assert z.testzip() is None and len(ns)==len(set(ns))
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and "\\" not in n for n in ns)
    return z
run=read("/actions/runs/"+str(pin["run"])); job=read("/actions/jobs/"+str(pin["job"]))
assert run["head_sha"]==pin["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
assert job["run_id"]==pin["run"] and job["runner_id"]==pin["runner_id"] and job["status"]=="completed" and job["conclusion"]=="failure"
assert [s["name"] for s in job["steps"] if s["conclusion"]=="failure"]==["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]
for name in ("Replay exact BAO parent and all 52 historical receipt archives","Replay exact BAP R1 terminal quotation obstruction and warning","Replay exact BAP R2 infrastructure failure and identical Lean candidate","Verify exact full cache and no-build requested imports","Check exact restored BAO independently certified module","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in job["steps"]),name
oldpath=Path("diagnostics/pz37bap/codeai-r3-yoshida-random-scan-entropy-convexity-v1/")
with archive(pin["full"]) as f,archive(pin["compact"]) as c:
    index=c.read("full-evidence-index.json"); assert sha(index)==pin["index_sha256"]
    idx=json.loads(index)
    assert len(idx)==len({r["path"] for r in idx})==68 and set(f.namelist())=={r["path"] for r in idx}
    assert len(c.namelist())==69 and set(c.namelist())==set(f.namelist())|{"full-evidence-index.json"}
    for r in idx:
        b=f.read(r["path"])
        assert r["included"] and len(b)==r["bytes"] and sha(b)==r["sha256"] and c.read(r["path"])==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    rawpack=f.read("fixed-pack.json")
    assert rawpack==(oldpath/"pack-r3.json").read_bytes() and blob(rawpack)==pin["pack_blob"] and sha(rawpack)==pin["pack_sha256"]
    op=json.loads(rawpack)
    assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k!="bap_r3_warning"}
    names=pack["groups"][0]["declarations"]
    assert names==op["groups"][0]["declarations"] and len(names)==10
    old=f.read(prefix+"Candidate.lean")
    assert old==(oldpath/"candidate.lean.txt").read_bytes() and blob(old)==pin["source_blob"]==op["groups"][0]["candidates"][0]["blob"] and sha(old)==pin["source_sha256"]
    assert len(old.decode().splitlines())==pin["source_lines"]==261
    assert re.findall(r"(?m)^#print axioms (\S+)\s*$",old.decode())==names
    craw=f.read(prefix+"full-source-evaluation.json"); assert sha(craw)==pin["coverage_sha256"]
    cov=json.loads(craw)
    assert cov==pin["coverage"] and cov["complete"] and cov["terminal"] and cov["partial"] is False and cov["observed_scope"]==[1,261] and cov["accounted_declarations"]==10
    mraw=f.read(prefix+"mcp-observation-1.json"); assert sha(mraw)==pin["raw_sha256"]
    raw=json.loads(mraw)["result"]; obs=raw["structuredContent"]["result"]
    assert raw["isError"] is False and len(raw["content"])==1 and json.loads(raw["content"][0]["text"])==obs
    assert obs["success"] is True and obs["partial"] is False and obs["timed_out"] is False and obs["still_elaborating_lines"] is None and obs["failed_dependencies"]==[]
    ax={}; diags=[]
    for item in obs["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",item["message"],re.S)
        if m:
            assert item["severity"]=="info" and m[1] not in ax
            ax[m[1]]=sorted(x.strip() for x in m[2].split(","))
        else:
            assert item["severity"]=="warning"
            diags.append({**item,"origin":"real_lean_mcp"})
    assert diags==cov["all_diagnostics"] and len(diags)==2 and all(x["line"]==247 and x["column"]==31 for x in diags)
    assert ax=={r["name"]:r["axioms"] for r in cov["rows"]}==pin["protected_axioms"] and len(ax)==10 and all(v==std for v in ax.values())
    rr=f.read(prefix+"receipt.json"); assert sha(rr)==pin["receipt_sha256"]
    rec=json.loads(rr)
    assert rec["status"]=="MCP_OBSTRUCTION" and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"] and rec["full_source_evaluation"]==cov
    assert rec["source_head"]==pin["head"] and rec["sha256"]==pin["source_sha256"]
    sr=f.read("summary.json"); ir=f.read("internal-obstruction.json")
    assert sha(sr)==pin["summary_sha256"] and sha(ir)==pin["obstruction_sha256"]
    summary=json.loads(sr); assert summary["records"]==[rec] and summary["winners"]=={} and summary["baseline_tree_preserved"]
    assert all(summary[k] is False for k in ("independent_ci_success","source_promoted","memory_promoted"))
    assert not any(n.startswith("GREEN/") for n in f.namelist())
    hist=cfg["bao_parent"]["historical_receipts"]; assert len(hist)==52
    pins={**hist,**pin["replayed_receipts"]}
    assert len(pins)==57 and sum(n.endswith("-replay.json") for n in pins)==55
    for name,digest in pins.items():
        b=(out/name).read_bytes()
        assert sha(b)==digest and b==f.read(name),name
    text=old.decode(); r=pin["repair"]
    assert text.count(r["old"])==1
    new=text.replace(r["old"],r["new"]).encode()
    entry=pack["groups"][0]["candidates"][0]
    assert Path(entry["path"]).read_bytes()==new and blob(new)==entry["blob"]==pin["repaired_blob"] and sha(new)==pin["repaired_sha256"]
    assert len(new.decode().splitlines())==261
    def contract(s):
        return (re.findall(r"(?m)^import .+$",s),re.findall(r"(?ms)^theorem .*? := by",s),re.findall(r"(?m)^#print axioms \S+\s*$",s))
    assert contract(text)==contract(new.decode())
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+(?:linter\.|quotPrecheck)",new.decode())
    receipt={"schema":"BAP_R3_WARNING_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"old_blob":blob(old),"old_source_sha256":sha(old),"repaired_sha256":sha(new),"repaired_blob":blob(new),"protected_axioms":ax,"complete_terminal_real_mcp":True,"errors":0,"warnings":2,"header_contract_preserved":True,"historical_receipts_rechecked":55,"parent_audit_files_rechecked":2,"full_files":len(idx),"compact_files":len(c.namelist()),"direct_lean_called":False,"failed_source_promoted":False,"current_candidate_lean_certified":False,"classification":"one_unreachable_unused_ring_tactic"}
    (out/"bap-r3-warning-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAP_R3_EXACT_WARNING_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
