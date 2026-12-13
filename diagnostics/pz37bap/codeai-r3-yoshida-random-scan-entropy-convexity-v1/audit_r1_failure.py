#!/usr/bin/env python3
"""Exact BAP R1 terminal MCP replay: quotation precheck and sequence linter."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
pack=json.loads(Path(os.environ["PACK"]).read_text())
cfg=pack["codeai_repair"]; pin=cfg["bap_r1_failure"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
prefix="BAP/BAPR1A0/"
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
assert job["run_id"]==pin["run"] and job["status"]=="completed" and job["conclusion"]=="failure"
assert [s["name"] for s in job["steps"] if s["conclusion"]=="failure"]==["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]
for name in ("Replay exact BAO parent and all 52 historical receipt archives","Verify exact full cache and no-build requested imports","Check exact restored BAO independently certified module","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
    assert any(s["name"]==name and s["conclusion"]=="success" for s in job["steps"]),name
oldpath=Path("_bap_r1_history")/Path("diagnostics/pz37bap/codeai-r1-yoshida-random-scan-entropy-convexity-v1/")
with archive(pin["full"]) as f,archive(pin["compact"]) as c:
    index=c.read("full-evidence-index.json")
    assert sha(index)==pin["index_sha256"]
    idx=json.loads(index)
    assert len(idx)==len({row["path"] for row in idx})==66 and set(f.namelist())=={row["path"] for row in idx}
    assert len(c.namelist())==67 and set(c.namelist())=={"full-evidence-index.json"}|{row["path"] for row in idx if row["included"]}
    for row in idx:
        b=f.read(row["path"])
        assert len(b)==row["bytes"] and sha(b)==row["sha256"],row["path"]
        if row["included"]: assert c.read(row["path"])==b
    assert f.read("fixed-head.txt").decode().strip()==pin["head"]
    rawpack=f.read("fixed-pack.json")
    assert rawpack==(oldpath/"pack-r1.json").read_bytes() and blob(rawpack)==pin["pack_blob"] and sha(rawpack)==pin["pack_sha256"]
    op=json.loads(rawpack)
    assert all(op[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert op["codeai_repair"]=={k:v for k,v in cfg.items() if k not in ("bap_r1_failure","bap_r2_infrastructure")}
    old=f.read(prefix+"Candidate.lean")
    assert old==(oldpath/"candidate.lean.txt").read_bytes() and blob(old)==pin["source_blob"] and sha(old)==pin["source_sha256"]
    assert len(old.decode().splitlines())==pin["source_lines"]==261
    assert op["groups"][0]["candidates"][0]["blob"]==pin["source_blob"]
    names=pack["groups"][0]["declarations"]
    assert names==op["groups"][0]["declarations"] and len(names)==10
    assert re.findall(r"(?m)^#print axioms (\S+)\s*$",old.decode())==names
    craw=f.read(prefix+"full-source-evaluation.json"); assert sha(craw)==pin["coverage_sha256"]
    cov=json.loads(craw)
    assert cov==pin["coverage"] and cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["observed_scope"]==[1,261] and cov["accounted_declarations"]==10
    mraw=f.read(prefix+"mcp-observation-1.json"); assert sha(mraw)==pin["raw_sha256"]
    raw=json.loads(mraw)["result"]; obs=raw["structuredContent"]["result"]
    assert raw["isError"] is False and len(raw["content"])==1 and json.loads(raw["content"][0]["text"])==obs
    assert obs["success"] is False and obs["partial"] is False and obs["timed_out"] is False and obs["still_elaborating_lines"] is None and obs["failed_dependencies"]==[]
    ax={}; diags=[]
    for item in obs["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",item["message"],re.S)
        if m:
            assert item["severity"]=="info" and m[1] not in ax
            ax[m[1]]=sorted(x.strip() for x in m[2].split(","))
        else:
            assert item["severity"] in ("error","warning")
            diags.append({**item,"origin":"real_lean_mcp"})
    assert diags==cov["all_diagnostics"] and sum(x["severity"]=="error" for x in diags)==20 and sum(x["severity"]=="warning" for x in diags)==1
    assert diags[0]["line"]==26 and "Unknown identifier" in diags[0]["message"] and "quotation precheck" in diags[0]["message"]
    assert len([x for x in diags if x["severity"]=="warning" and x["line"]==113])==1
    assert ax=={row["name"]:row["axioms"] for row in cov["rows"] if row["axioms"] is not None} and len(ax)==8
    assert {n:v for n,v in ax.items() if v==std}==pin["protected_axioms"] and len(pin["protected_axioms"])==2
    assert all(v==std or v==std+["sorryAx"] for v in ax.values())
    assert set(names)-set(ax)=={n for n in names if n.endswith("_average_cont") or n.endswith("_scan_preservation")}
    rec=json.loads(f.read(prefix+"receipt.json"))
    assert rec["status"]=="MCP_OBSTRUCTION" and rec["mcp_gate"]=="HOLD" and rec["direct_called"] is False and rec["gate_order"]==["real_lean_mcp"]
    assert rec["sha256"]==pin["source_sha256"] and rec["source_head"]==pin["head"] and rec["full_source_evaluation"]==cov
    summary=json.loads(f.read("summary.json"))
    assert summary["records"]==[rec] and summary["winners"]=={} and summary["baseline_tree_preserved"]
    assert all(summary[k] is False for k in ("independent_ci_success","source_promoted","memory_promoted"))
    hist=cfg["bao_parent"]["historical_receipts"]; assert len(hist)==52
    for name,digest in hist.items():
        b=(out/name).read_bytes()
        assert sha(b)==digest and b==f.read(name),name
    name="bao-parent-replay.json"
    assert sha(f.read(name))==pin["parent_sha256"] and (out/name).read_bytes()==f.read(name)
    for name in ("bao-sandbox-byte-audit.json","bao-independent-byte-audit.json"):
        assert (out/name).read_bytes()==f.read(name),name
    text=old.decode(); new=text
    for r in pin["repairs"]:
        assert new.count(r["old"])==1
        new=new.replace(r["old"],r["new"])
    new=new.encode(); entry=pack["groups"][0]["candidates"][0]
    assert Path(entry["path"]).read_bytes()==new and blob(new)==entry["blob"]==pin["repaired_blob"]
    assert len(new.decode().splitlines())==pin["repaired_lines"]==261
    def contract(s):
        return (re.findall(r"(?m)^import .+$",s),re.findall(r"(?ms)^theorem .*? := by",s),re.findall(r"(?m)^#print axioms \S+\s*$",s))
    assert contract(text)==contract(new.decode())
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+(?:linter\.|quotPrecheck)",new.decode())
    receipt={"schema":"BAP_R1_FAILURE_REPLAY_V1","head":pin["head"],"run":pin["run"],"job":pin["job"],"old_source_sha256":sha(old),"repaired_sha256":sha(new),"repaired_blob":blob(new),"protected_axioms":pin["protected_axioms"],"complete_terminal_real_mcp":True,"errors":20,"warnings":1,"header_contract_preserved":True,"historical_receipts_rechecked":len(hist),"full_files":len(idx),"compact_files":len(c.namelist()),"direct_lean_called":False,"failed_source_promoted":False,"current_candidate_lean_certified":False,"classification":"quotation_precheck_and_unnecessary_sequence_focus"}
    (out/"bap-r1-failure-replay.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    print("BAP_R1_EXACT_FAILURE_REPLAY_SUCCESS",json.dumps(receipt,sort_keys=True),flush=True)
