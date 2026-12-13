#!/usr/bin/env python3
"""Exact BAN R2 terminal failure replay, including R1 replay on its original fixed pack."""
import hashlib,io,json,os,re,shutil,subprocess,sys,tempfile,urllib.request,urllib.error,zipfile
from pathlib import Path,PurePosixPath
PREFIX="BAN/BANR2A0/"
STANDARD=["Classical.choice","Quot.sound","propext"]
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def j(z,n): return json.loads(z.read(n))
def headers(s): return re.findall(r"(?ms)^theorem .*? := by",s)
def verify(full,compact,pack,out):
    cfg=pack["codeai_repair"]; pin=cfg["ban_r2_failure"]
    for z in (full,compact):
        names=z.namelist()
        assert len(names)==len(set(names)) and z.testzip() is None
        assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and "\\" not in n for n in names)
    idx=j(compact,"full-evidence-index.json")
    assert sha(compact.read("full-evidence-index.json"))==pin["index_sha256"]
    assert len(idx)==pin["full_files"]==63 and len({r["path"] for r in idx})==63
    assert set(full.namelist())=={r["path"] for r in idx}
    assert set(compact.namelist())==set(full.namelist())|{"full-evidence-index.json"}
    for row in idx:
        b=full.read(row["path"])
        assert row["included"] is True and len(b)==row["bytes"] and sha(b)==row["sha256"] and compact.read(row["path"])==b
    assert full.read("fixed-head.txt").decode().strip()==pin["head"]
    oldraw=full.read("fixed-pack.json")
    assert sha(oldraw)==pin["historical_pack_sha256"] and blob(oldraw)==pin["historical_pack_blob"]
    oldpack=json.loads(oldraw)
    assert all(oldpack[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert oldpack["codeai_repair"]=={k:v for k,v in cfg.items() if k!="ban_r2_failure"}
    for name,digest in pin["pinned_files"].items(): assert sha(full.read(name))==digest,name
    old=full.read(PREFIX+"Candidate.lean")
    assert sha(old)==pin["source_sha256"] and blob(old)==pin["source_blob"] and len(old.decode().splitlines())==pin["source_lines"]==241
    assert oldpack["groups"][0]["candidates"][0]["blob"]==pin["source_blob"]
    names=pack["groups"][0]["declarations"]
    assert names==oldpack["groups"][0]["declarations"] and len(names)==6
    assert re.findall(r"(?m)^#print axioms (\S+)\s*$",old.decode())==names
    cov=j(full,PREFIX+"full-source-evaluation.json")
    assert cov["origin"]=="real_lean_mcp" and cov["proof_authority"] is False
    assert cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["still_elaborating_lines"] is None
    assert cov["source_sha256"]==sha(old) and cov["source_lines"]==cov["last_audit_line"]==241 and cov["observed_scope"]==[1,241]
    assert cov["expected_declarations"]==cov["accounted_declarations"]==6
    raw=j(full,PREFIX+"mcp-observation-1.json")["result"]
    assert raw["isError"] is False and len(raw["content"])==1
    obs=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==obs
    assert obs["success"] is False and obs["partial"] is False and obs["timed_out"] is False and obs["still_elaborating_lines"] is None and obs["failed_dependencies"]==[]
    ax={}; audit_lines={}; diagnostics=[]
    for item in obs["items"]:
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",item["message"],re.S)
        if m:
            assert item["severity"]=="info" and m[1] not in ax
            ax[m[1]]=sorted(x.strip() for x in m[2].split(","))
            audit_lines[m[1]]=item["line"]
        else:
            assert item["severity"]=="error" and item["message"]=="Unknown constant \x60Finset.singleton\x60"
            diagnostics.append({**item,"origin":"real_lean_mcp"})
    assert diagnostics==cov["all_diagnostics"] and len(diagnostics)==pin["errors"]==16 and pin["warnings"]==0
    assert [[d["line"],d["column"]] for d in diagnostics]==pin["diagnostics"]
    assert ax==pin["row_axioms"] and set(ax)==set(names)
    assert {n:v for n,v in ax.items() if v==STANDARD}==pin["protected_axioms"]
    assert [r["name"] for r in cov["rows"]]==names
    for row in cov["rows"]:
        n=row["name"]
        assert row["axioms"]==ax[n] and row["audit_line"]==audit_lines[n]
        if n==names[4]:
            assert row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and row["diagnostics"]==[] and ax[n]==STANDARD
        else:
            assert row["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in ax[n] and row["diagnostics"]
        assert all(d in diagnostics for d in row["diagnostics"])
    rec=j(full,PREFIX+"receipt.json"); obstruction=j(full,"internal-obstruction.json")
    assert rec["candidate"]=="BANR2A0" and rec["source_head"]==pin["head"]
    assert rec["blob"]==blob(old) and rec["sha256"]==sha(old)
    assert rec["status"]=="MCP_OBSTRUCTION" and rec["mcp_gate"]=="HOLD" and rec["gate_order"]==["real_lean_mcp"]
    assert rec["direct_called"] is False and rec["source_promoted"] is False and rec["memory_promoted"] is False
    assert rec["full_source_evaluation"]==cov and obstruction["coverage"]==cov and obstruction["record"]==rec
    assert obstruction["source_sha256"]==sha(old) and obstruction["independent_ci_success"] is False
    hist=pin["historical_receipts"]
    assert len(hist)==49 and set(hist)=={n for n in full.namelist() if n.endswith("-replay.json")}
    previous=cfg["ban_r1_failure"]["historical_receipts"]
    assert {k:v for k,v in hist.items() if k!="ban-r1-failure-replay.json"}==previous
    for n,digest in previous.items():
        b=(out/n).read_bytes()
        assert sha(b)==digest and b==full.read(n),n
    for n in ("bam-sandbox-audit.json","bam-independent-audit.json","bam-publication-audit.json"):
        assert (out/n).read_bytes()==full.read(n),n
    # Execute the exact R2 R1-audit implementation against the original R2 pack,
    # not the enlarged R3 configuration. Copy only the pinned historical inputs
    # into the disposable workspace, retaining the current actual parent replay.
    oldpath=Path("diagnostics/pz37ban/codeai-r2-yoshida-integrated-entropy-propagation-v1")
    histpath=Path("_ban_r2_history")/oldpath
    assert (histpath/"pack-r2.json").read_bytes()==oldraw
    assert (histpath/"candidate.lean.txt").read_bytes()==old
    assert blob((histpath/"audit_r1_failure.py").read_bytes())==pin["historical_r1_audit_blob"]
    assert not oldpath.exists()
    oldpath.parent.mkdir(parents=True,exist_ok=True)
    shutil.copytree(histpath,oldpath)
    with tempfile.TemporaryDirectory(prefix="ban-r1-replay-",dir=os.environ["RUNNER_TEMP"]) as td:
        tmp=Path(td); evidence=tmp/"warm-evidence"; evidence.mkdir()
        for n in list(previous)+["bam-sandbox-audit.json","bam-independent-audit.json","bam-publication-audit.json"]:
            (evidence/n).write_bytes((out/n).read_bytes())
        env={**os.environ,"PACK":str(oldpath/"pack-r2.json"),"RUNNER_TEMP":str(tmp)}
        subprocess.run([sys.executable,str(oldpath/"audit_r1_failure.py")],env=env,check=True,timeout=600)
        r1=(evidence/"ban-r1-failure-replay.json").read_bytes()
        assert sha(r1)==hist["ban-r1-failure-replay.json"] and r1==full.read("ban-r1-failure-replay.json")
        target=out/"ban-r1-failure-replay.json"
        if target.exists(): assert target.read_bytes()==r1
        else: target.write_bytes(r1)
    assert all(sha((out/n).read_bytes())==h for n,h in hist.items())
    s=old.decode(); edit=pin["repair"]
    assert s.count(edit["old"])==1 and edit=={"old":"Finset.singleton e","new":"Singleton.singleton e"}
    repaired=s.replace(edit["old"],edit["new"],1)
    assert headers(s)==headers(repaired) and len(headers(s))==6
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+(?:linter\.|quotPrecheck)",repaired)
    new=repaired.encode(); entry=pack["groups"][0]["candidates"][0]
    assert Path(entry["path"]).read_bytes()==new and blob(new)==entry["blob"]==pin["repaired_source_blob"]
    assert sha(new)==pin["repaired_source_sha256"] and len(repaired.splitlines())==pin["repaired_source_lines"]==241
    result={"schema":"BAN_R2_FAILURE_REPLAY_V1","head":pin["head"],"failed_run":pin["run"],"failed_job":pin["job"],"canonical":pack["baseline_commit"],"full_digest":pin["full_original"]["digest"],"compact_digest":pin["compact"]["digest"],"full_index_verified":63,"compact_files_verified":63,"source_sha256":sha(old),"source_blob":blob(old),"complete_terminal_real_mcp":True,"declarations":6,"errors":16,"warnings":0,"protected_axioms":pin["protected_axioms"],"observed_axioms":ax,"failed_sorryAx_rows":5,"direct_lean_called":False,"failed_candidate_promoted":False,"historical_receipts":hist,"historical_actual_archives_rechecked":True,"r1_exact_audit_reexecuted":True,"repaired_source_blob":blob(new),"new_source_sha256":sha(new),"notation_repairs":1,"header_contract_preserved":True,"current_candidate_lean_certified":False}
    b=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    target=out/"ban-r2-failure-replay.json"
    if target.exists(): assert target.read_bytes()==b
    else: target.write_bytes(b)
    return result
def main():
    assert os.environ["GITHUB_REPOSITORY"]=="itakura-hidetoshi/4d-mass-gap"
    pack=json.loads(Path(os.environ["PACK"]).read_text()); pin=pack["codeai_repair"]["ban_r2_failure"]
    root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
    h={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
    def read(path):
        with urllib.request.urlopen(urllib.request.Request(root+path,headers=h),timeout=30) as res: return json.load(res)
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,req,fp,code,msg,headers,newurl): return None
    def archive(p):
        a=read("/actions/artifacts/"+str(p["artifact"]))
        assert not a["expired"] and a["size_in_bytes"]==p["bytes"] and a["digest"]=="sha256:"+p["digest"]
        assert a["workflow_run"]["id"]==pin["run"] and a["workflow_run"]["head_sha"]==pin["head"]
        req=urllib.request.Request(root+"/actions/artifacts/"+str(a["id"])+"/zip",headers=h)
        try:
            urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
            raise AssertionError("expected archive redirect")
        except urllib.error.HTTPError as e:
            assert e.code in (301,302,303,307,308)
            location=e.headers["Location"]
        assert location.startswith("https://")
        with urllib.request.urlopen(location,timeout=60) as res: raw=res.read(p["bytes"]+1)
        assert len(raw)==p["bytes"] and sha(raw)==p["digest"]
        return zipfile.ZipFile(io.BytesIO(raw))
    run=read("/actions/runs/"+str(pin["run"]))
    assert run["head_sha"]==pin["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
    job=read("/actions/jobs/"+str(pin["job"]))
    assert job["run_id"]==pin["run"] and job["runner_id"]==pin["runner_id"] and job["status"]=="completed" and job["conclusion"]=="failure"
    assert [s["name"] for s in job["steps"] if s["conclusion"]=="failure"]==["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]
    for name in ("Re-evaluate BAM parent and all historical failure and certification evidence","Verify exact full cache and no-build requested imports","Check exact restored BAM independently certified module","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
        assert len([s for s in job["steps"] if s["name"]==name and s["conclusion"]=="success"])==1,name
    out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
    with archive(pin["full_original"]) as full,archive(pin["compact"]) as compact:
        result=verify(full,compact,pack,out)
    print("BAN_R2_ACTUAL_FAILURE_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
if __name__=="__main__": main()
