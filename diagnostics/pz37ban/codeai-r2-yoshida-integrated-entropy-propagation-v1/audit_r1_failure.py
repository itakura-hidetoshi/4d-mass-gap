#!/usr/bin/env python3
"""Replay the exact BAN R1 full-source terminal obstruction and bounded R2 repair."""
import hashlib, io, json, os, re, urllib.request, urllib.error, zipfile
from pathlib import Path, PurePosixPath
PREFIX="BAN/BANR1A0/"
STANDARD=["Classical.choice","Quot.sound","propext"]
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def j(z,n): return json.loads(z.read(n))
def headers(s): return re.findall(r"(?ms)^theorem .*? := by",s)
def verify(full,compact,pack,out):
    cfg=pack["codeai_repair"]; pin=cfg["ban_r1_failure"]
    for z in (full,compact):
        names=z.namelist()
        assert len(names)==len(set(names)) and z.testzip() is None
        assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and "\\" not in n for n in names)
    index=j(compact,"full-evidence-index.json")
    assert sha(compact.read("full-evidence-index.json"))==pin["index_sha256"]
    assert len(index)==pin["full_files"]==62 and len({r["path"] for r in index})==62
    assert set(full.namelist())=={r["path"] for r in index}
    assert set(compact.namelist())==set(full.namelist())|{"full-evidence-index.json"}
    for row in index:
        b=full.read(row["path"])
        assert row["included"] is True and len(b)==row["bytes"] and sha(b)==row["sha256"] and compact.read(row["path"])==b
    assert full.read("fixed-head.txt").decode().strip()==pin["head"]
    oldraw=full.read("fixed-pack.json")
    assert sha(oldraw)==pin["historical_pack_sha256"] and blob(oldraw)==pin["historical_pack_blob"]
    oldpack=json.loads(oldraw)
    assert all(oldpack[k]==pack[k] for k in ("schema","baseline_commit","baseline_mgap4d_tree","baseline_blobs","codeai_pin","imports"))
    assert oldpack["codeai_repair"]=={k:v for k,v in cfg.items() if k!="ban_r1_failure"}
    for name,digest in pin["pinned_files"].items(): assert sha(full.read(name))==digest,name
    old=full.read(PREFIX+"Candidate.lean")
    assert sha(old)==pin["source_sha256"] and blob(old)==pin["source_blob"] and len(old.decode().splitlines())==238
    assert oldpack["groups"][0]["candidates"][0]["blob"]==pin["source_blob"]
    names=pack["groups"][0]["declarations"]
    assert names==oldpack["groups"][0]["declarations"] and len(names)==6
    assert re.findall(r"(?m)^#print axioms (\S+)\s*$",old.decode())==names
    cov=j(full,PREFIX+"full-source-evaluation.json")
    assert cov["origin"]=="real_lean_mcp" and cov["proof_authority"] is False
    assert cov["complete"] is True and cov["terminal"] is True and cov["partial"] is False and cov["still_elaborating_lines"] is None
    assert cov["source_sha256"]==sha(old) and cov["source_lines"]==cov["last_audit_line"]==238 and cov["observed_scope"]==[1,238]
    assert cov["expected_declarations"]==cov["accounted_declarations"]==6
    raw=j(full,PREFIX+"mcp-observation-1.json")["result"]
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
        elif item["severity"] in ("error","warning"):
            diagnostics.append({**item,"origin":"real_lean_mcp"})
        else:
            assert item["severity"]=="info" and item["line"]==226 and item["message"].startswith("Try this:")
    assert diagnostics==cov["all_diagnostics"]
    assert len(diagnostics)==30 and sum(d["severity"]=="error" for d in diagnostics)==28 and sum(d["severity"]=="warning" for d in diagnostics)==2
    assert [(d["line"],d["severity"]) for d in diagnostics[:3]]==[(30,"error"),(31,"error"),(34,"error")]
    assert "quotation precheck" in diagnostics[0]["message"] and all("letMVar" in d["message"] for d in diagnostics[1:3])
    assert {n:ax.get(n) for n in names}==pin["row_axioms"] and set(ax)==set(names)-{names[3]}
    assert [r["name"] for r in cov["rows"]]==names
    for row in cov["rows"]:
        n=row["name"]
        assert row["axioms"]==ax.get(n)
        if n in ax: assert row["audit_line"]==audit_lines[n]
        if n==names[4]:
            assert row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and row["diagnostics"]==[] and ax[n]==STANDARD
        elif n==names[3]:
            assert row["status"]=="DIAGNOSTIC_PRESENT_NO_AXIOM_PRINT"
        else:
            assert row["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in ax[n]
    assert {n:v for n,v in ax.items() if v==STANDARD}==pin["protected_axioms"]
    rec=j(full,PREFIX+"receipt.json"); obstruction=j(full,"internal-obstruction.json")
    assert rec["candidate"]=="BANR1A0" and rec["source_head"]==pin["head"]
    assert rec["blob"]==blob(old) and rec["sha256"]==sha(old)
    assert rec["status"]=="MCP_OBSTRUCTION" and rec["mcp_gate"]=="HOLD" and rec["gate_order"]==["real_lean_mcp"]
    assert rec["direct_called"] is False and rec["source_promoted"] is False and rec["memory_promoted"] is False
    assert rec["full_source_evaluation"]==cov and obstruction["coverage"]==cov and obstruction["record"]==rec
    assert obstruction["source_sha256"]==sha(old) and obstruction["independent_ci_success"] is False
    hist=pin["historical_receipts"]
    assert len(hist)==48 and set(hist)=={n for n in full.namelist() if n.endswith("-replay.json")}
    assert {k:v for k,v in hist.items() if k!="bam-parent-replay.json"}==cfg["parent_sandbox"]["historical_receipts"]
    for n,digest in hist.items():
        actual=(out/n).read_bytes()
        assert sha(actual)==digest and actual==full.read(n),n
    parent=j(full,"bam-parent-replay.json")
    assert parent["historical_actual_archives_rechecked"] is True and all(parent[k] is True for k in ("sandbox_verified","independent_verified","publication_verified"))
    for n in ("bam-sandbox-audit.json","bam-independent-audit.json","bam-publication-audit.json"):
        assert (out/n).read_bytes()==full.read(n),n
    s=old.decode(); repaired=s
    assert len(pin["repairs"])==7
    for edit in pin["repairs"]:
        assert repaired.count(edit["old"])==1 and edit["old"]!=edit["new"]
        repaired=repaired.replace(edit["old"],edit["new"],1)
    assert headers(s)==headers(repaired) and len(headers(s))==6
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+(?:linter\.|quotPrecheck)",repaired)
    new=repaired.encode(); entry=pack["groups"][0]["candidates"][0]
    assert Path(entry["path"]).read_bytes()==new and blob(new)==entry["blob"]==pin["repaired_source_blob"]
    assert sha(new)==pin["repaired_source_sha256"] and len(repaired.splitlines())==pin["repaired_source_lines"]==241
    result={"schema":"BAN_R1_FAILURE_REPLAY_V1","head":pin["head"],"failed_run":pin["run"],"failed_job":pin["job"],"canonical":pack["baseline_commit"],"full_digest":pin["full_original"]["digest"],"compact_digest":pin["compact"]["digest"],"full_index_verified":62,"compact_files_verified":62,"source_sha256":sha(old),"source_blob":blob(old),"complete_terminal_real_mcp":True,"declarations":6,"errors":28,"warnings":2,"protected_axioms":pin["protected_axioms"],"observed_axioms":ax,"missing_axiom_print":[names[3]],"failed_sorryAx_rows":4,"direct_lean_called":False,"failed_candidate_promoted":False,"historical_receipts":hist,"historical_actual_archives_rechecked":True,"repaired_source_blob":blob(new),"new_source_sha256":sha(new),"notation_repairs":3,"proof_repairs":4,"header_contract_preserved":True,"current_candidate_lean_certified":False}
    b=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    target=out/"ban-r1-failure-replay.json"
    if target.exists(): assert target.read_bytes()==b
    else: target.write_bytes(b)
    return result

def main():
    assert os.environ["GITHUB_REPOSITORY"]=="itakura-hidetoshi/4d-mass-gap"
    pack=json.loads(Path(os.environ["PACK"]).read_text()); pin=pack["codeai_repair"]["ban_r1_failure"]
    root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
    headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
    def read(path):
        with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as res: return json.load(res)
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,req,fp,code,msg,headers,newurl): return None
    def archive(p):
        a=read("/actions/artifacts/"+str(p["artifact"]))
        assert not a["expired"] and a["size_in_bytes"]==p["bytes"] and a["digest"]=="sha256:"+p["digest"]
        assert a["workflow_run"]["id"]==pin["run"] and a["workflow_run"]["head_sha"]==pin["head"]
        req=urllib.request.Request(root+"/actions/artifacts/"+str(a["id"])+"/zip",headers=headers)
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
    with archive(pin["full_original"]) as full, archive(pin["compact"]) as compact:
        result=verify(full,compact,pack,out)
    print("BAN_R1_ACTUAL_FAILURE_REPLAY_SUCCESS",json.dumps(result,sort_keys=True),flush=True)
if __name__=="__main__": main()
