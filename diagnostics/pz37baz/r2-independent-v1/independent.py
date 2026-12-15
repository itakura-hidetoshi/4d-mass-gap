#!/usr/bin/env python3
"""Independent fresh-run certification; bind the old Sandbox separately, never use its candidate olean."""
import hashlib, io, json, os, pathlib, subprocess, sys, urllib.request, zipfile, re
from pathlib import Path
d=Path(sys.argv[2])
p=json.loads(Path(os.environ["PACK"]).read_text())
c=json.loads((Path(__file__).parent/"fixed-sandbox.json").read_text())
cfg=p["codeai_repair"]
H=lambda b: hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def git(*args): return subprocess.check_output(["git",*args],text=True).strip()
def api(path):
    q=urllib.request.Request(os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"baz-r2-independent"})
    with urllib.request.urlopen(q,timeout=120) as r: return json.load(r)
def write(name,x): (d/name).write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")
decl=p["groups"][0]["declarations"]
expected={n:["Classical.choice","Quot.sound","propext"] for n in decl}
packpath=Path(os.environ["PACK"])
candidate=Path(p["groups"][0]["candidates"][0]["path"])
archive=d/"sandbox-r2.zip"
nested=["bay-formal-leaf.zip","bay-independent.zip","bay-publication.zip","bay-sandbox.zip","baz-r1-obstruction.zip"]
def check_root():
    req(p["baseline_commit"]==c["root"] and cfg["baseline_tree"]==c["root_tree"] and git("rev-parse","HEAD")==os.environ["EXACT_HEAD"] and git("rev-parse",c["root"]+"^{tree}")==c["root_tree"] and git("rev-parse","HEAD:MGAP4D")==p["baseline_mgap4d_tree"],"root/head binding")
    req(blob(packpath.read_bytes())==c["pack_blob"] and H(packpath.read_bytes())==c["pack_sha256"],"fixed pack")
    req(blob(candidate.read_bytes())==c["source_blob"] and H(candidate.read_bytes())==c["source_sha256"],"fixed candidate")
    for n,b in {"run_codeai.py":c["evaluator_blob"],"verify_parents.py":c["verifier_blob"]}.items():
        req(blob((packpath.parent/n).read_bytes())==b,"fixed evaluator/verifier "+n)
    req(git("rev-parse",c["head"]+":"+str(candidate))==c["source_blob"],"historical source Git binding")
    req(len(decl)==8 and len(set(decl))==8,"declaration scope")
    req(git("rev-parse",c["head"]+"^{tree}")==c["head_tree"] and git("rev-parse","HEAD^")==c["head"],"fixed Sandbox parent")
    req(git("rev-parse",c["head"]+":"+str(packpath))==c["pack_blob"],"historical pack")
    req(git("rev-parse",c["head"]+":"+c["sandbox_workflow"])==c["workflow_blob"] and blob(Path(c["sandbox_workflow"]).read_bytes())==c["workflow_blob"],"unchanged Sandbox workflow")
    req(set(git("diff","--name-only",c["head"],"HEAD").splitlines())==set(c["independent_paths"]),"only independent additions")
def check_record(r,s,head):
    req(s["head"]==head and s["baseline_commit"]==c["root"] and s["baseline_tree_preserved"] is True and s["records"]==[r] and s["winners"]=={"BAZ":c["source_sha256"]},"summary/receipt binding")
    req(r["source_head"]==head and r["blob"]==c["source_blob"] and r["sha256"]==c["source_sha256"] and r["gate_order"]==["real_lean_mcp","direct_lean","output"] and r["mcp_gate"]==r["direct_gate"]=="SUCCESS" and r["mcp_called"] is True and r["direct_called"] is True and r["exit_code"]==0,"ordered evaluation")
    req(r["status"]=="DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY" and r["mcp_audit"]==r["direct_audit"] and r["mcp_audit"]["axioms"]==expected and r["mcp_audit"]["error_count"]==r["mcp_audit"]["warning_count"]==0 and r["mcp_audit"]["sorryAx"] is False and r["mcp_audit"]["audited_declarations"]==decl,"strict audit")
    for k in ("full_source_evaluation","direct_full_source_evaluation"):
        a=r[k]
        req(a["complete"] is True and a["terminal"] is True and a["accounted_declarations"]==a["expected_declarations"]==8 and a["source_sha256"]==c["source_sha256"] and not a["all_diagnostics"],"full coverage "+k)
        req([v["name"] for v in a["rows"]]==decl and {v["name"]:v["axioms"] for v in a["rows"]}==expected and all(v["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and not v["diagnostics"] for v in a["rows"]),"declaration inventory "+k)
    req(s["independent_ci_success"] is False and s["source_promoted"] is False and s["mcp_client_starts"]==1 and 2<=s["mcp_calls"]<=cfg["max_mcp_calls"],"evaluation scope")
def old_job():
    run=api("/actions/runs/"+str(c["run"]))
    req(run["head_sha"]==c["head"] and run["event"]=="pull_request" and run["status"]=="completed" and run["conclusion"]=="success","fixed Sandbox run")
    jobs=api("/actions/runs/"+str(c["run"])+"/jobs?per_page=100")["jobs"]
    j=[j for j in jobs if j["id"]==c["job"] and j["conclusion"]=="success"]
    req(len(j)==1 and j[0]["runner_name"] and type(j[0]["runner_id"]) is int and j[0]["runner_id"]==c["runner_id"] and j[0]["runner_name"]==c["runner_name"],"prior runner identity")
    st={v["name"]:v["conclusion"] for v in j[0]["steps"]}
    req(all(st.get(n)=="success" for n in ("Exact root, fixed candidate and source preflight","Verify actual canonical publication and historical parent archives","Reobserve parent eight axioms and explicitly build unchanged import targets","Actual same-session Lean MCP full-source observation then direct Lean","Preserve complete Sandbox success or obstruction evidence")),"prior mandatory stages")
    return j[0]
def old_archive():
    req(archive.stat().st_size==c["bytes"] and H(archive.read_bytes())==c["zip_sha256"],"prior ZIP bytes")
    with zipfile.ZipFile(archive) as z:
        req(z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==c["members"],"prior ZIP inventory/CRC")
        keys={"fixed-pack.json":"pack_sha256","GREEN/BAZ.lean":"source_sha256","summary.json":"summary_sha256","GREEN/receipt.json":"receipt_sha256","BAZ/BAZR2A0/receipt.json":"candidate_receipt_sha256","BAZ/BAZR2A0/full-source-evaluation.json":"mcp_diagnostics_sha256","BAZ/BAZR2A0/direct-full-source-evaluation.json":"direct_diagnostics_sha256","BAZ/BAZR2A0/direct.log":"direct_log_sha256"}
        req(all(H(z.read(n))==c[k] for n,k in keys.items()),"prior member hashes")
        req(z.read("fixed-pack.json")==packpath.read_bytes() and z.read("fixed-head.txt").decode().strip()==c["head"] and z.read("GREEN/BAZ.lean")==z.read("BAZ/BAZR2A0/Candidate.lean")==candidate.read_bytes(),"old archive/checkout exact binding")
        r=json.loads(z.read("GREEN/receipt.json")); s=json.loads(z.read("summary.json")); check_record(r,s,c["head"])
        req(r["full_source_evaluation"]==json.loads(z.read("BAZ/BAZR2A0/full-source-evaluation.json")) and r["direct_full_source_evaluation"]==json.loads(z.read("BAZ/BAZR2A0/direct-full-source-evaluation.json")),"old full diagnostic binding")
        cr=json.loads(z.read("BAZ/BAZR2A0/receipt.json"))
        req(cr["gate_order"]==["real_lean_mcp","direct_lean"] and r=={**cr,"gate_order":["real_lean_mcp","direct_lean","output"]},"old candidate versus GREEN receipt exact output transition")
        req(H(z.read("BAZ/BAZR2A0/direct.log"))==r["direct_log_sha256"],"old direct log binding")
        req(all(H(z.read(n))==v for n,v in c["extra_member_hashes"].items()),"old additional member hashes")
        req(set(n for n in z.namelist() if n.endswith(".zip"))==set(nested),"old nested inventory")
        for n in nested:
            req(z.read(n)==(d/n).read_bytes(),"old vs fresh historical ZIP "+n)
            with zipfile.ZipFile(io.BytesIO(z.read(n))) as q: req(q.testzip() is None,"old nested CRC "+n)
        return r
check_root()
if sys.argv[1]=="history":
    j=old_job()
    meta=api("/actions/artifacts/"+str(c["artifact"]))
    req(not meta["expired"] and meta["workflow_run"]["id"]==c["run"] and meta["digest"]=="sha256:"+c["zip_sha256"] and meta["size_in_bytes"]==c["bytes"],"prior artifact origin")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(c["artifact"])+"/zip","-o",str(archive)],check=True)
    old=old_archive()
    req(not Path("codeai_candidates").exists(),"candidate evaluated before fresh MCP")
    req(os.environ["RUNNER_NAME"]!=j["runner_name"] and int(os.environ["GITHUB_RUN_ID"])!=c["run"],"runner/run independence")
    write("sandbox-r2-receipt.json",old)
    write("sandbox-r2-history.json",{"verified":True,"run":c["run"],"job":c["job"],"runner":j["runner_name"],"runner_id":j["runner_id"],"source_sha256":c["source_sha256"],"zip_sha256":c["zip_sha256"],"members":c["members"],"nested_exact":len(nested)})
elif sys.argv[1]=="compare":
    old=old_archive()
    hist=json.loads((d/"sandbox-r2-history.json").read_text())
    j=old_job()
    req(hist["verified"] and hist["runner_id"]==j["runner_id"] and hist["runner"]==j["runner_name"],"prior runner receipt")
    current=int(os.environ["GITHUB_RUN_ID"])
    run=api("/actions/runs/"+str(current))
    req(current!=c["run"] and run["head_sha"]==os.environ["EXACT_HEAD"],"independent run binding")
    jobs=api("/actions/runs/"+str(current)+"/jobs?per_page=100")["jobs"]
    jj=[v for v in jobs if v["name"]=="independent" and v["runner_name"]==os.environ["RUNNER_NAME"]]
    req(len(jj)==1 and type(jj[0]["runner_id"]) is int and jj[0]["runner_id"]>0 and jj[0]["runner_id"]!=j["runner_id"] and jj[0]["runner_name"]!=j["runner_name"],"actual distinct runner")
    r=json.loads((d/"GREEN/receipt.json").read_text()); s=json.loads((d/"summary.json").read_text())
    check_record(r,s,os.environ["EXACT_HEAD"])
    req(old==json.loads((d/"sandbox-r2-receipt.json").read_text()) and r["mcp_audit"]==r["direct_audit"]==old["mcp_audit"]==old["direct_audit"],"independent exact axiom comparison")
    req((d/"GREEN/BAZ.lean").read_bytes()==candidate.read_bytes()==(d/"BAZ/BAZR2A0/Candidate.lean").read_bytes(),"independent exact candidate")
    for k,n in (("full_source_evaluation","full-source-evaluation.json"),("direct_full_source_evaluation","direct-full-source-evaluation.json")):
        req(r[k]==json.loads((d/"BAZ/BAZR2A0"/n).read_text()),"independent diagnostic receipt")
    req(H((d/"BAZ/BAZR2A0/direct.log").read_bytes())==r["direct_log_sha256"],"direct log binding")
    cr=json.loads((d/"BAZ/BAZR2A0/receipt.json").read_text())
    req(cr["gate_order"]==["real_lean_mcp","direct_lean"] and r=={**cr,"gate_order":["real_lean_mcp","direct_lean","output"]},"fresh candidate versus GREEN receipt exact output transition")
    replay=json.loads((d/"r1-obstruction-replay.json").read_text())
    req(replay["verified"] is True and replay["new_source_blob"]==c["source_blob"] and replay["new_source_sha256"]==c["source_sha256"] and replay["terminal_declarations"]==8 and replay["standard_rows"]==6 and replay["errors"]==1 and replay["parent_nested_exact"]==4,"fresh R1 obstruction replay")
    req(H((d/"r1-obstruction-replay.json").read_bytes())==c["extra_member_hashes"]["r1-obstruction-replay.json"],"exact R1 replay receipt")
    parent=json.loads((d/"bay-parent-reobservation.json").read_text()); pub=json.loads((d/"publication-receipt.json").read_text()); ready=json.loads((d/"mcp-import-readiness.json").read_text())
    req(parent["canonical"]==pub["canonical"]==c["root"] and parent["fresh_new_root_axioms"] is True and parent["actual_archive_checked"] is True and parent["axioms"]=={n:cfg["parent"]["expected_axioms"] for n in cfg["parent"]["declarations"]} and pub["success"] is True and pub["cache_validation"]=="exact_no_build_imports_success" and ready["success"] is True and ready["candidate_evaluated"] is False,"fresh parent/runtime")
    versions=json.loads((d/"actual-mcp-package-versions.json").read_text())["observed"]
    req(any(all(v.get(k)==x for k,x in cfg["required_versions"].items()) for v in versions),"fixed actual MCP versions")
    receipt={"schema":"BAZ_R2_INDEPENDENT_V1","head":s["head"],"root":c["root"],"root_tree":c["root_tree"],"prior_head":c["head"],"prior_root":c["root"],"prior_run":c["run"],"prior_job":c["job"],"prior_runner":j["runner_name"],"prior_runner_id":j["runner_id"],"run":os.environ["GITHUB_RUN_ID"],"job":jj[0]["id"],"runner":jj[0]["runner_name"],"runner_id":jj[0]["runner_id"],"source_sha256":c["source_sha256"],"source_blob":c["source_blob"],"publication_run":cfg["baseline_ci"]["publication_run"],"declarations":8,"theorems":8,"definitions":0,"axioms":expected,"candidate_bytes_match":True,"independent_ci_success":True,"source_promoted":False,"olean_equality_required":False,"files":{str(x.relative_to(d)):H(x.read_bytes()) for x in sorted(d.rglob("*")) if x.is_file() and x.name!="independent-receipt.json"}}
    write("independent-receipt.json",receipt)
    print("BAZ R2 independent exact source, actual distinct runner and 8 declaration axiom comparison SUCCESS")
else: raise RuntimeError("unknown stage")
