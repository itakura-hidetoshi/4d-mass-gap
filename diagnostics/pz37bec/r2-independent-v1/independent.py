#!/usr/bin/env python3
"""BEC R2: original archive re-audit, fresh real MCP/direct Lean and distinct runner."""
import hashlib,json,os,subprocess,sys,urllib.request,zipfile
from pathlib import Path
d=Path(sys.argv[2]); c=json.loads((Path(__file__).parent/"fixed-sandbox.json").read_text())
packpath=Path(os.environ["PACK"]); p=json.loads(packpath.read_text()); cfg=p["codeai_repair"]
candidate=Path(p["groups"][0]["candidates"][0]["path"])
decl=p["groups"][0]["declarations"]
expected={n:["Classical.choice","Quot.sound","propext"] for n in decl}
archive=d/"sandbox-r2.zip"
nested=[]
stable=['bec-r1-repair.json', 'verified-archive-index.json', 'parent-history-receipt.json', 'publication-receipt.json', 'bec-support-reobservation.json']
# support reobservation is created during prebuild, so compare it at final stage.
H=lambda b:hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def req(ok,msg):
    if not ok:raise RuntimeError(msg)
def git(*args):return subprocess.check_output(["git",*args],text=True).strip()
def api(path):
    q=urllib.request.Request(os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bec-r2-independent"})
    with urllib.request.urlopen(q,timeout=120) as r:return json.load(r)
def write(name,x):(d/name).write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")
def fh(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1024*1024),b""):h.update(b)
    return h.hexdigest()
def filehash(path):
    with path.open("rb") as f:return fh(f)
def same(f,g):
    while True:
        a,b=f.read(1024*1024),g.read(1024*1024)
        if a!=b:return False
        if not a:return True
def check_root():
    req(p["baseline_commit"]==c["root"] and cfg["baseline_tree"]==c["root_tree"] and git("rev-parse","HEAD")==os.environ["EXACT_HEAD"] and git("rev-parse",c["root"]+"^{tree}")==c["root_tree"] and git("rev-parse","HEAD:MGAP4D")==p["baseline_mgap4d_tree"]==c["math_tree"],"root/head binding")
    req(blob(packpath.read_bytes())==c["pack_blob"] and git("rev-parse",c["head"]+":"+str(packpath))==c["pack_blob"],"fixed pack")
    req(blob(candidate.read_bytes())==c["source_blob"] and H(candidate.read_bytes())==c["source_sha256"] and git("rev-parse",c["head"]+":"+str(candidate))==c["source_blob"],"fixed candidate")
    for n,b in c["script_blobs"].items():
        req(blob((packpath.parent/n).read_bytes())==b and git("rev-parse",c["head"]+":"+str(packpath.parent/n))==b,"unchanged evaluator/verifier "+n)
    req(len(decl)==9 and len(set(decl))==9,"declaration scope")
    req(git("rev-parse",c["head"]+"^{tree}")==c["head_tree"] and git("rev-parse","HEAD^")==c["head"],"fixed Sandbox parent")
    req(git("rev-parse",c["head"]+":"+c["sandbox_workflow"])==c["workflow_blob"] and blob(Path(c["sandbox_workflow"]).read_bytes())==c["workflow_blob"],"unchanged Sandbox workflow")
    req(set(git("diff","--name-only",c["head"],"HEAD").splitlines())==set(c["independent_paths"])==set(git("diff","--diff-filter=A","--name-only",c["head"],"HEAD").splitlines()),"only independent additions")
def check_record(r,s,head):
    req(r["group"]=="BEC" and r["candidate"]=="BECR2A0","candidate identity")
    req(s["head"]==head and s["baseline_commit"]==c["root"] and s["baseline_tree_preserved"] is True and s["records"]==[r] and s["winners"]=={"BEC":c["source_sha256"]},"summary/receipt binding")
    req(r["source_head"]==head and r["blob"]==c["source_blob"] and r["sha256"]==c["source_sha256"] and r["gate_order"]==["real_lean_mcp","direct_lean","output"] and r["mcp_gate"]==r["direct_gate"]=="SUCCESS" and r["mcp_called"] is True and r["direct_called"] is True and r["exit_code"]==0,"ordered evaluation")
    req(r["status"]=="DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY" and r["mcp_audit"]==r["direct_audit"] and r["mcp_audit"]["axioms"]==expected and r["mcp_audit"]["error_count"]==r["mcp_audit"]["warning_count"]==0 and r["mcp_audit"]["sorryAx"] is False and r["mcp_audit"]["audited_declarations"]==decl,"strict audit")
    for k in ("full_source_evaluation","direct_full_source_evaluation"):
        a=r[k]
        req(a["origin"]==("real_lean_mcp" if k=="full_source_evaluation" else "direct_lean"),"full-source origin "+k)
        req(a["complete"] is True and a["terminal"] is True and a["accounted_declarations"]==a["expected_declarations"]==9 and a["source_sha256"]==c["source_sha256"] and not a["all_diagnostics"],"full coverage "+k)
        req([v["name"] for v in a["rows"]]==decl and {v["name"]:v["axioms"] for v in a["rows"]}==expected and all(v["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and not v["diagnostics"] for v in a["rows"]),"declaration inventory "+k)
    req(s["independent_ci_success"] is False and s["source_promoted"] is False and s["mcp_client_starts"]==1 and 2<=s["mcp_calls"]<=cfg["max_mcp_calls"],"evaluation scope")
def old_job():
    run=api("/actions/runs/"+str(c["run"]))
    req(run["head_sha"]==c["head"] and run["event"]=="pull_request" and run["status"]=="completed" and run["conclusion"]=="success","fixed Sandbox run")
    j=api("/actions/jobs/"+str(c["job"]))
    req(j["run_id"]==c["run"] and j["conclusion"]=="success" and j["runner_name"] and type(j["runner_id"]) is int and j["id"]==c["job"] and j["runner_id"]==api("/actions/jobs/"+str(c["job"]))["runner_id"] and j["runner_id"]>0,"prior runner identity")
    st={v["name"]:v["conclusion"] for v in j["steps"]}
    req(all(st.get(n)=="success" for n in c["required_steps"]),"prior mandatory stages")
    return j
def old_archive(final=False):
    req(archive.stat().st_size==c["bytes"] and filehash(archive)==c["zip_sha256"],"prior ZIP bytes")
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        req(z.testzip() is None and len(names)==len(set(names)),"prior ZIP inventory/CRC")
        req(z.read("fixed-pack.json")==packpath.read_bytes() and z.read("fixed-head.txt").decode().strip()==c["head"] and z.read("GREEN/BEC.lean")==z.read("BEC/BECR2A0/Candidate.lean")==candidate.read_bytes(),"old archive/checkout exact binding")
        r=json.loads(z.read("GREEN/receipt.json"));s=json.loads(z.read("summary.json"))
        req(s==c["observed_summary"],"old summary identical to fixed Sandbox archive")
        check_record(r,s,c["head"])
        for k,n in (("full_source_evaluation","full-source-evaluation.json"),("direct_full_source_evaluation","direct-full-source-evaluation.json")):
            req(r[k]==json.loads(z.read("BEC/BECR2A0/"+n)),"old full diagnostic binding")
        cr=json.loads(z.read("BEC/BECR2A0/receipt.json"))
        req(cr["gate_order"]==["real_lean_mcp","direct_lean"] and r=={**cr,"gate_order":["real_lean_mcp","direct_lean","output"]},"old candidate versus GREEN receipt exact output transition")
        req(H(z.read("BEC/BECR2A0/direct.log"))==r["direct_log_sha256"],"old direct log binding")
        req(set(n for n in names if n.endswith(".zip"))==set(nested),"old nested inventory")
        for n in stable:
            if n=="bec-support-reobservation.json" and not final:continue
            req(z.read(n)==(d/n).read_bytes(),"old/fresh historical audit byte identity "+n)
        req({n for n in names if n.endswith("-repair.json")}==set(stable[:-4]),"repair inventory")
        for rev in range(1,2):
            rep=json.loads(z.read(f"bec-r{rev}-repair.json"))
            req(rep["statements_preserved"]==(7 if rev==1 else 9) and rep["complete_space_binders"]==(["BEC_top","BEC_edge"] if rev==1 else []) and rep["wilson_statement_preserved"] and rep["notation_preserved"] and rep["new_blob"]==c["source_blob"],"BEC exact repair evidence")
        if c["revision"]=="r2":
            import re
            oldsrc=subprocess.check_output(["git","show","23cfee1d57869f0c4aea669aae0314280b2e33b3:diagnostics/pz37bec/path-r1-v1/candidate.lean.txt"])
            corrected,total=re.subn(rb"(theorem p4Q2PZ37BEC_(?:top|edge) [^\n]+\n    )\[Nontrivial E\]",rb"\1[CompleteSpace E] [Nontrivial E]",oldsrc)
            req(total==2 and corrected==candidate.read_bytes() and blob(oldsrc)=="289538899de3e06daa2e8dc7f122994fcf419a45","independent exact complete-space repair")
        req(len(names)==c["members"]==33,"R2 archive inventory")
        req(json.loads(z.read("parent-history-receipt.json"))["parent_source_blob"]==cfg["parent"]["source_blob"],"BEB repaired parent binding")
        for idx,n in enumerate(nested,1):
            rep=json.loads(z.read(n[:-4]+"-repair.json"))
            req(rep["statements_preserved"]==9 and z.read(n)==(d/n).read_bytes() and H(z.read(n))==rep["archive_sha256"],"repair history")
            with zipfile.ZipFile(d/n) as inner:req(inner.testzip() is None,"repair CRC")


        hashes={}
        for n in sorted(names):
            with z.open(n) as f:hashes[n]=fh(f)
        req(hashes==c["sandbox_files"],"fixed full sandbox member inventory")
        return r,hashes
check_root()
if sys.argv[1]=="history":
    j=old_job()
    meta=api("/actions/artifacts/"+str(c["artifact"]))
    req(not meta["expired"] and meta["workflow_run"]["id"]==c["run"] and meta["workflow_run"]["head_sha"]==c["head"] and meta["digest"]=="sha256:"+c["zip_sha256"] and meta["size_in_bytes"]==c["bytes"],"prior artifact origin")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","1200","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(c["artifact"])+"/zip","-o",str(archive)],check=True)
    old,hashes=old_archive()
    req(not Path("codeai_candidates").exists(),"candidate evaluated before fresh MCP")
    req(os.environ["RUNNER_NAME"]!=j["runner_name"] and int(os.environ["GITHUB_RUN_ID"])!=c["run"],"runner/run independence")
    write("sandbox-r2-receipt.json",old)
    write("sandbox-r2-history.json",{"verified":True,"run":c["run"],"job":c["job"],"runner":j["runner_name"],"runner_id":j["runner_id"],"source_sha256":c["source_sha256"],"zip_sha256":c["zip_sha256"],"members":len(hashes),"nested_exact":len(nested),"files":hashes})
    print("BEC_R2_SANDBOX_BYTE_AUDIT_SUCCESS "+json.dumps({"members_crc":len(hashes),"members_sha256":hashes,"runner_id":j["runner_id"]},sort_keys=True))
elif sys.argv[1]=="compare":
    old,hashes=old_archive(final=True)
    hist=json.loads((d/"sandbox-r2-history.json").read_text());j=old_job()
    req(hist["verified"] and hist["runner_id"]==j["runner_id"] and hist["runner"]==j["runner_name"] and hist["files"]==hashes,"prior runner receipt and all member hashes")
    current=int(os.environ["GITHUB_RUN_ID"]);run=api("/actions/runs/"+str(current))
    req(current!=c["run"] and run["head_sha"]==os.environ["EXACT_HEAD"],"independent run binding")
    jobs=api("/actions/runs/"+str(current)+"/jobs?per_page=100")["jobs"]
    jj=[v for v in jobs if v["name"]=="independent" and v["runner_name"]==os.environ["RUNNER_NAME"]]
    req(len(jj)==1 and type(jj[0]["runner_id"]) is int and jj[0]["runner_id"]>0 and jj[0]["runner_id"]!=j["runner_id"] and jj[0]["runner_name"]!=j["runner_name"],"actual distinct runner")
    r=json.loads((d/"GREEN/receipt.json").read_text());s=json.loads((d/"summary.json").read_text())
    check_record(r,s,os.environ["EXACT_HEAD"])
    req((d/"fixed-head.txt").read_text().strip()==os.environ["EXACT_HEAD"] and (d/"fixed-pack.json").read_bytes()==packpath.read_bytes(),"independent exact checkout")
    req(old==json.loads((d/"sandbox-r2-receipt.json").read_text()) and r["mcp_audit"]==r["direct_audit"]==old["mcp_audit"]==old["direct_audit"],"independent exact axiom comparison")
    req((d/"GREEN/BEC.lean").read_bytes()==candidate.read_bytes()==(d/"BEC/BECR2A0/Candidate.lean").read_bytes(),"independent exact candidate")
    for k,n in (("full_source_evaluation","full-source-evaluation.json"),("direct_full_source_evaluation","direct-full-source-evaluation.json")):
        req(r[k]==json.loads((d/"BEC/BECR2A0"/n).read_text()),"independent diagnostic receipt")
    req(H((d/"BEC/BECR2A0/direct.log").read_bytes())==r["direct_log_sha256"],"direct log binding")
    cr=json.loads((d/"BEC/BECR2A0/receipt.json").read_text())
    req(cr["gate_order"]==["real_lean_mcp","direct_lean"] and r=={**cr,"gate_order":["real_lean_mcp","direct_lean","output"]},"fresh candidate versus GREEN receipt exact output transition")
    parent=json.loads((d/"beb-parent-reobservation.json").read_text());pub=json.loads((d/"publication-receipt.json").read_text());ready=json.loads((d/"mcp-import-readiness.json").read_text());support=json.loads((d/"bec-support-reobservation.json").read_text())
    req(parent["canonical"]==pub["canonical"]==support["canonical"]==c["root"] and parent["fresh_new_root_axioms"] is True and parent["actual_archive_checked"] is True and parent["axioms"]=={n:cfg["parent"]["expected_axioms"] for n in cfg["parent"]["declarations"]} and support["axioms"]=={n:cfg["parent"]["expected_axioms"] for n in cfg["support_declarations"]} and pub["success"] is True and pub["cache_validation"]=="exact_no_build_imports_success" and ready["success"] is True and ready["candidate_evaluated"] is False,"fresh parent/runtime")
    versions=json.loads((d/"actual-mcp-package-versions.json").read_text())["observed"]
    req(any(all(v.get(k)==x for k,x in cfg["required_versions"].items()) for v in versions),"fixed actual MCP versions")
    receipt={"schema":"BEC_R2_INDEPENDENT_V1","head":s["head"],"root":c["root"],"root_tree":c["root_tree"],"prior_head":c["head"],"prior_root":c["root"],"prior_run":c["run"],"prior_job":c["job"],"prior_runner":j["runner_name"],"prior_runner_id":j["runner_id"],"run":os.environ["GITHUB_RUN_ID"],"job":jj[0]["id"],"runner":jj[0]["runner_name"],"runner_id":jj[0]["runner_id"],"source_sha256":c["source_sha256"],"source_blob":c["source_blob"],"publication_run":cfg["baseline_ci"]["publication_run"],"declarations":9,"theorems":9,"definitions":0,"axioms":expected,"candidate_bytes_match":True,"independent_ci_success":True,"source_promoted":False,"olean_equality_required":False,"old_sandbox_member_count":len(hashes),"old_sandbox_sha256":c["zip_sha256"],"parent_history_exact":True,"shared_nested_exact":len(nested),"files":{str(x.relative_to(d)):filehash(x) for x in sorted(d.rglob("*")) if x.is_file() and x.name!="independent-receipt.json"}}
    write("independent-receipt.json",receipt)
    print("BEC R2 independent exact source, actual distinct runner and 9 declaration axiom comparison SUCCESS")
else:raise RuntimeError("unknown stage")

