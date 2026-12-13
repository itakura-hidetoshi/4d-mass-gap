#!/usr/bin/env python3
"""Replay exact BAM R1 terminal type mismatch and constrain R2 to one proof line."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path, PurePosixPath
STANDARD = {"Classical.choice", "Quot.sound", "propext"}
P = "BAM/BAMR1A0/"
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def j(z,n): return json.loads(z.read(n))
def headers(s): return re.findall(r"(?ms)^theorem .*? := by",s)
def verify(full,compact,pack,out):
    pin=pack["codeai_repair"]["bam_r1_failure"]
    for z in (full,compact):
        names=z.namelist()
        assert len(names)==len(set(names)) and z.testzip() is None
        assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") for n in names)
    idx=j(compact,"full-evidence-index.json")
    assert sha(compact.read("full-evidence-index.json"))==pin["index_sha256"]
    assert len(idx)==pin["full_files"]==57 and len({r["path"] for r in idx})==57
    assert set(full.namelist())=={r["path"] for r in idx}
    assert set(compact.namelist())==set(full.namelist())|{"full-evidence-index.json"}
    for row in idx:
        raw=full.read(row["path"])
        assert row["included"] is True and len(raw)==row["bytes"] and sha(raw)==row["sha256"] and compact.read(row["path"])==raw
    assert full.read("fixed-head.txt").decode().strip()==pin["head"]
    oldraw=full.read("fixed-pack.json")
    assert sha(oldraw)==pin["historical_pack_sha256"] and blob(oldraw)==pin["historical_pack_blob"]
    oldpack=json.loads(oldraw)
    for key in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"):
        assert oldpack[key]==pack[key]
    assert oldpack["codeai_repair"]=={k:v for k,v in pack["codeai_repair"].items() if k!="bam_r1_failure"}
    for n,h in pin["pinned_files"].items(): assert sha(full.read(n))==h
    old=full.read(P+"Candidate.lean"); s=old.decode()
    assert sha(old)==pin["source_sha256"] and blob(old)==pin["source_blob"] and len(s.splitlines())==pin["source_lines"]==297
    assert oldpack["groups"][0]["candidates"][0]["blob"]==pin["source_blob"]
    names=pack["groups"][0]["declarations"]
    assert names==oldpack["groups"][0]["declarations"] and len(names)==4
    assert re.findall(r"(?m)^#print axioms (\S+)\s*$",s)==names
    cov=j(full,P+"full-source-evaluation.json")
    assert cov["origin"]=="real_lean_mcp" and cov["proof_authority"] is False
    assert cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["still_elaborating_lines"] is None
    assert cov["source_sha256"]==sha(old) and cov["source_lines"]==cov["last_audit_line"]==297 and cov["observed_scope"]==[1,297]
    assert cov["expected_declarations"]==cov["accounted_declarations"]==4
    raw=j(full,P+"mcp-observation-1.json")["result"]
    assert raw["isError"] is False and len(raw["content"])==1
    obs=raw["structuredContent"]["result"]
    assert json.loads(raw["content"][0]["text"])==obs
    assert obs["success"] is False and obs["partial"] is False and obs["timed_out"] is False and obs["still_elaborating_lines"] is None and obs["failed_dependencies"]==[]
    ax={}; audit_lines={}; diagnostics=[]
    for item in obs["items"]:
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",item["message"],re.S)
        if match:
            assert item["severity"]=="info" and match[1] not in ax
            ax[match[1]]=sorted(x.strip() for x in match[2].split(","))
            audit_lines[match[1]]=item["line"]
        else:
            assert item["severity"]=="error"
            diagnostics.append({**item,"origin":"real_lean_mcp"})
    assert diagnostics==cov["all_diagnostics"]==pin["expected_diagnostics"] and len(diagnostics)==1
    assert [(d["severity"],d["line"],d["column"]) for d in diagnostics]==[("error",214,9)]
    assert diagnostics[0]["message"].startswith("Type mismatch\n  add_le_add_right")
    assert ax==pin["observed_axioms"] and set(ax)==set(names)
    protected={n:a for n,a in ax.items() if set(a)==STANDARD}
    failed=[n for n in names if "sorryAx" in ax[n]]
    assert protected==pin["protected_axioms"] and set(protected)==set(names[:3])
    assert failed==pin["failed_axiom_obstructions"]==names[3:]
    assert set(ax[names[3]])==STANDARD|{"sorryAx"}
    assert [r["name"] for r in cov["rows"]]==names
    for r in cov["rows"]:
        assert r["axioms"]==ax[r["name"]] and r["audit_line"]==audit_lines[r["name"]]
        ds=[d for d in diagnostics if r["declaration_line"]<=d["line"]<=r["end_line"]]
        assert r["diagnostics"]==ds and r["status"]==("AXIOM_OBSTRUCTION" if r["name"] in failed else "AXIOM_OBSERVED_STANDARD_ONLY")
    receipt=j(full,P+"receipt.json")
    assert receipt["candidate"]=="BAMR1A0" and receipt["source_head"]==pin["head"]
    assert receipt["sha256"]==sha(old) and receipt["blob"]==blob(old)
    assert receipt["full_source_evaluation"]==cov and receipt["mcp_diagnostics"]==diagnostics
    assert receipt["failure_stage"]=="real_lean_mcp" and receipt["mcp_gate"]=="HOLD" and receipt["status"]=="MCP_OBSTRUCTION"
    assert receipt["gate_order"]==["real_lean_mcp"] and receipt["mcp_called"] is True and receipt["direct_called"] is False
    assert receipt["direct_seconds"]==0 and receipt["exit_code"] is None
    assert all(receipt[k] is False for k in ("independent_ci_success","source_promoted","memory_promoted"))
    assert not any(n.startswith("GREEN/") or n.endswith("Candidate.olean") or n.endswith("direct.log") for n in full.namelist())
    ob=j(full,"internal-obstruction.json")
    assert ob["coverage"]==cov and ob["record"]==receipt and ob["source_sha256"]==sha(old) and ob["independent_ci_success"] is False
    summary=j(full,"summary.json")
    assert summary["head"]==pin["head"] and summary["baseline_commit"]==pack["baseline_commit"]
    assert summary["mcp_calls"]==summary["mcp_client_starts"]==1 and summary["winners"]=={}
    assert summary["records"]==[receipt] and summary["baseline_tree_preserved"] is True
    assert all(summary[k] is False for k in ("independent_ci_success","source_promoted","memory_promoted"))
    hist=pin["historical_receipts"]
    assert len(hist)==46 and set(hist)=={n for n in full.namelist() if n.endswith("-replay.json")}
    assert {k:v for k,v in hist.items() if k!="bal-parent-replay.json"}==pack["codeai_repair"]["parent_sandbox"]["historical_receipts"]
    for n,h in hist.items():
        actual=(out/n).read_bytes()
        assert sha(actual)==h and actual==full.read(n),n
    assert j(full,"bal-parent-replay.json")["historical_actual_archives_rechecked"] is True
    changes=pin["repairs"]; assert [r["line"] for r in changes]==[214]
    lines=s.splitlines(keepends=True)
    for change in changes:
        n=change["line"]; assert lines[n-1]==change["old"]+"\n" and change["old"]!=change["new"]
        assert sum(r["declaration_line"]<n<=r["end_line"] for r in cov["rows"])==1
        lines[n-1]=change["new"]+"\n"
    repaired="".join(lines); new=repaired.encode()
    assert headers(s)==headers(repaired) and len(headers(s))==4
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",repaired)
    entry=pack["groups"][0]["candidates"][0]
    assert Path(entry["path"]).read_bytes()==new and blob(new)==entry["blob"]==pin["repaired_source_blob"]
    assert sha(new)==pin["repaired_source_sha256"] and len(repaired.splitlines())==pin["repaired_source_lines"]
    result={"schema":"BAM_R1_FAILURE_REPLAY_V1","head":pin["head"],"failed_run":pin["run"],"failed_job":pin["job"],"canonical":pack["baseline_commit"],"full_digest":pin["full_original"]["digest"],"compact_digest":pin["compact"]["digest"],"full_index_verified":57,"compact_files_verified":57,"source_sha256":sha(old),"source_blob":blob(old),"complete_terminal_real_mcp":True,"declarations":4,"errors":1,"warnings":0,"protected_axioms":protected,"observed_axioms":ax,"failed_axiom_obstructions":failed,"failed_sorryAx_rows":1,"direct_lean_called":False,"failed_candidate_promoted":False,"historical_receipts":hist,"historical_actual_archives_rechecked":True,"repaired_source_blob":blob(new),"new_source_sha256":sha(new),"proof_only_repairs":1,"theorem_contract_preserved":True,"current_candidate_lean_certified":False}
    raw=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    target=out/"bam-r1-failure-replay.json"
    if target.exists(): assert target.read_bytes()==raw
    else: target.write_bytes(raw)
    return result

def main():
    assert os.environ["GITHUB_REPOSITORY"]=="itakura-hidetoshi/4d-mass-gap"
    pack=json.loads(Path(os.environ["PACK"]).read_text())
    pin=pack["codeai_repair"]["bam_r1_failure"]
    assert type(pin["runner_id"]) is int and pin["runner_id"]>0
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
        req=urllib.request.Request(root+"/actions/artifacts/"+str(p["artifact"])+"/zip",headers=h)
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
    for name in ("Re-evaluate BAL parent and all historical failure and certification evidence","Verify exact full cache and no-build requested imports","Check exact restored BAL independently certified module","Preserve all candidate and cache evidence","Preserve compact current audit companion"):
        steps=[s for s in job["steps"] if s["name"]==name]
        assert len(steps)==1 and steps[0]["conclusion"]=="success"
    out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
    with archive(pin["full_original"]) as full, archive(pin["compact"]) as compact:
        result=verify(full,compact,pack,out)
    print("BAM_R1_ACTUAL_FAILURE_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
if __name__=="__main__": main()
