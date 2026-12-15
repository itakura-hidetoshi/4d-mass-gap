#!/usr/bin/env python3
"""Bind exact BAY publication, certified source, archived lineage, and reobserve eight declarations."""
import hashlib, io, json, os, pathlib, re, subprocess, sys, urllib.request, zipfile
from pathlib import Path
p=json.load(open(os.environ["PACK"])); cfg=p["codeai_repair"]; par=cfg["parent"]; pub=cfg["baseline_ci"]
d=Path(sys.argv[2]); d.mkdir(parents=True,exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def write(name,obj): (d/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
def git(*args): return subprocess.check_output(["git",*args],text=True).strip()
def api(path):
    url=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+path
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"baz-r1-exact-parent-gate"})
    with urllib.request.urlopen(q,timeout=120) as x: return json.load(x)
def archive(label,aid,digest,run):
    meta=api("/actions/artifacts/"+str(aid))
    req(not meta["expired"] and meta["digest"]=="sha256:"+digest and meta["workflow_run"]["id"]==run,"artifact origin "+label)
    path=d/(label+".zip")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(aid)+"/zip","-o",str(path)],check=True)
    raw=path.read_bytes()
    req(H(raw)==digest and len(raw)==meta["size_in_bytes"],"artifact bytes "+label)
    z=zipfile.ZipFile(io.BytesIO(raw))
    req(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"archive integrity "+label)
    return z
def axioms(text):
    return {n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text) if n in par["declarations"]}
def clean(text):
    return not re.search(r"(?m)^(?:error:|[^:\n]+:\d+:\d+:\s*error:)",text)
expected={n:par["expected_axioms"] for n in par["declarations"]}
parent=Path(p["imports"][0].replace(".","/")+".lean")
def blob(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def run_ok(run_id,head,event):
    r=api("/actions/runs/"+str(run_id))
    req(r["head_sha"]==head and r["event"]==event and r["status"]=="completed" and r["conclusion"]=="success","exact successful run "+str(run_id))
    return r
def job_ok(run_id,job_id,runner,steps):
    jobs=api("/actions/runs/"+str(run_id)+"/jobs?per_page=100")["jobs"]
    found=[j for j in jobs if j["id"]==job_id]
    req(len(found)==1 and found[0]["conclusion"]=="success" and found[0]["runner_id"]==runner,"exact successful job "+str(job_id))
    st={s["name"]:s["conclusion"] for s in found[0]["steps"]}
    req(all(st.get(n)=="success" for n in steps),"required job steps "+str(job_id))
    return found[0]
if sys.argv[1]=="history":
    req(pub["canonical"]==p["baseline_commit"] and pub["conclusion"]=="success","publication root")
    req(git("rev-parse",p["baseline_commit"]+"^{tree}")==cfg["baseline_tree"],"fixed canonical tree")
    req(git("hash-object",str(parent))==par["source_blob"] and H(parent.read_bytes())==par["source_sha256"],"exact canonical parent source")
    pr=api("/pulls/"+str(par["formal_pr"]))
    req(pr["merged"] is True and pr["merge_commit_sha"]==p["baseline_commit"] and pr["head"]["sha"]==par["formal_head"] and pr["base"]["ref"]==cfg["baseline_branch"],"formal merge binding")
    merge=api("/git/commits/"+p["baseline_commit"])
    test=api("/git/commits/"+par["test_merge"])
    req(merge["tree"]["sha"]==test["tree"]["sha"]==cfg["baseline_tree"] and [x["sha"] for x in merge["parents"]]==[par["prior_root"],par["formal_head"]] and [x["sha"] for x in test["parents"]]==[par["prior_root"],par["formal_head"]],"formal merge/test tree binding")
    run=run_ok(pub["publication_run"],p["baseline_commit"],"push")
    req(run["path"]==".github/workflows/pr-lean-fast-check.yml","publication workflow")
    job_ok(pub["publication_run"],pub["publication_job"],pub["publication_runner"],pub["publication_required_steps"])
    jobs=api("/actions/runs/"+str(pub["publication_run"])+"/jobs?per_page=100")["jobs"]
    req(any(j["id"]==pub["publication_receipt_job"] and j["name"]=="Publish MCP CI completion receipt" and j["conclusion"]=="success" for j in jobs),"publication completion receipt")
    req(any(j["name"]=="Changed Lean fast check" and j["conclusion"]=="skipped" for j in jobs),"publication used exact relay")
    run_ok(par["formal_run"],par["formal_head"],"pull_request")
    job_ok(par["formal_run"],par["formal_job"],par["formal_runner"],["Run changed Lean fast check","Prepare independently checked added-leaf delta","Publish certified added-leaf delta"])
    run_ok(par["independent_run"],par["independent_head"],"pull_request")
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Compare independent 8 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve complete Sandbox success or obstruction evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("bay-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bay-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bay-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bay-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bay-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bay-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==36,"sandbox archive coverage")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BAY.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        with archive("bay-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bay-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==39 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BAY_R4_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==8,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BAY.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r4.zip")== (d/"bay-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==8 and set(nested)=={"sandbox-r4.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r4.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    # Independently bind actual R1 failure and replay the exact source/pack transition.
    fail=cfg["r1_obstruction"]
    r=api("/actions/runs/"+str(fail["run"]))
    req(r["head_sha"]==fail["head"] and r["event"]=="pull_request" and r["status"]=="completed" and r["conclusion"]=="failure","R1 run binding")
    jobs=api("/actions/runs/"+str(fail["run"])+"/jobs?per_page=100")["jobs"]
    found=[j for j in jobs if j["id"]==fail["job"] and j["conclusion"]=="failure"]
    req(len(found)==1,"R1 failed job")
    st={s["name"]:s["conclusion"] for s in found[0]["steps"]}
    req(all(st.get(n)=="success" for n in ("Exact root, fixed candidate and source preflight","Verify actual canonical publication and historical parent archives","Restore pinned R14 evaluator and test fixed CodeAI boundary","Reobserve parent eight axioms and explicitly build unchanged import targets","Preserve complete Sandbox success or obstruction evidence")) and st.get("Actual same-session Lean MCP full-source observation then direct Lean")=="failure","R1 failure boundary")
    with archive("baz-r1-obstruction",fail["artifact"],fail["zip_sha256"],fail["run"]) as z:
        req((d/"baz-r1-obstruction.zip").stat().st_size==fail["bytes"] and len(z.namelist())==fail["members"],"R1 inventory")
        pre="BAZ/BAZR1A0/"
        keys={"fixed-pack.json":"pack_sha256",pre+"Candidate.lean":"source_sha256","summary.json":"summary_sha256",pre+"receipt.json":"receipt_sha256",pre+"full-source-evaluation.json":"diagnostics_sha256",pre+"mcp-observation-1.json":"observation_sha256","bay-parent-reobservation.json":"parent_reobservation_sha256","canonical-dependency-prebuild.log":"prebuild_log_sha256","parent-history-receipt.json":"parent_history_sha256","publication-receipt.json":"publication_receipt_sha256"}
        req(all(H(z.read(n))==fail[k] for n,k in keys.items()),"R1 exact member hashes")
        priorpackraw=z.read("fixed-pack.json"); priorpack=json.loads(priorpackraw); repaired=z.read(pre+"Candidate.lean")
        req(blob(priorpackraw)==fail["pack_blob"] and z.read("fixed-head.txt").decode().strip()==fail["head"] and blob(repaired)==fail["source_blob"]==priorpack["groups"][0]["candidates"][0]["blob"],"R1 source/pack/head")
        import copy
        xp=copy.deepcopy(priorpack)
        xp["groups"][0]["candidates"]=p["groups"][0]["candidates"]
        xp["codeai_repair"]["scope"]=cfg["scope"]
        xp["codeai_repair"]["r1_obstruction"]=fail
        xp["preparation_status"]=p["preparation_status"]
        req(xp==p and len(p["groups"][0]["candidates"])==1,"R2 exact pack scope")
        summary=json.loads(z.read("summary.json")); receipt=json.loads(z.read(pre+"receipt.json")); diag=json.loads(z.read(pre+"full-source-evaluation.json"))
        req(summary["head"]==fail["head"] and summary["baseline_commit"]==p["baseline_commit"] and summary["baseline_tree_preserved"] is True and summary["winners"]=={} and summary["records"]==[receipt] and summary["mcp_client_starts"]==1 and summary["mcp_calls"]==2,"R1 failure summary")
        req(receipt["blob"]==fail["source_blob"] and receipt["sha256"]==fail["source_sha256"] and receipt["source_head"]==fail["head"] and receipt["status"]=="MCP_OBSTRUCTION" and receipt["failure_stage"]=="real_lean_mcp" and receipt["direct_called"] is False and receipt["mcp_gate"]=="HOLD" and receipt["full_source_evaluation"]==diag,"R1 exact obstruction receipt")
        decl=p["groups"][0]["declarations"]
        req(diag["source_sha256"]==fail["source_sha256"] and diag["terminal"] is True and diag["complete"] is True and diag["accounted_declarations"]==8 and [x["name"] for x in diag["rows"]]==decl,"R1 terminal declarations")
        errors=diag["all_diagnostics"]
        req(len(errors)==1 and errors[0]["line"]==fail["diagnostic_line"]==90 and errors[0]["severity"]=="error" and "Tactic "+chr(96)+"rewrite"+chr(96)+" failed" in errors[0]["message"] and "(fun U =>" in errors[0]["message"],"R1 exact pointwise rewrite failure")
        for i,row in enumerate(diag["rows"]):
            if i in fail["obstruction_indices"]:
                req(row["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in row["axioms"],"R1 positivity/order obstruction")
            else:
                req(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and row["axioms"]==par["expected_axioms"] and not row["diagnostics"],"R1 unaffected declaration")
        req(fail["obstruction_indices"]==[3,4] and fail["standard_rows"]==6 and diag["rows"][3]["diagnostics"]==errors and not diag["rows"][4]["diagnostics"],"R1 dependency obstruction inventory")
        nested=[n for n in z.namelist() if n.endswith(".zip")]
        req(set(nested)=={"bay-formal-leaf.zip","bay-independent.zip","bay-publication.zip","bay-sandbox.zip"} and all(z.read(n)==(d/n).read_bytes() for n in nested),"R1 parent ZIP byte identity")
        for n in nested:
            with zipfile.ZipFile(io.BytesIO(z.read(n))) as q: req(q.testzip() is None,"R1 nested CRC")
    
    lin=cfg["draft_lineage"]
    raw=subprocess.check_output(["git","show",lin["head"]+":"+lin["path"]])
    candidate=p["groups"][0]["candidates"][0]
    req(blob(raw)==lin["blob"] and blob(repaired)==fail["source_blob"]==lin["root_bound_blob"],"draft identity")
    req(raw.count("ℝ≥0)".encode())==5 and raw.replace("ℝ≥0)".encode(),b"NNReal)")==repaired,"exact five-binder repair")
    req([i+1 for i,(a,b) in enumerate(zip(raw.splitlines(),repaired.splitlines())) if a!=b]==lin["changed_lines"] and len(raw.splitlines())==len(repaired.splitlines()),"exact draft line changes")
    oldblock="    Eventually.of_forall fun U => by\n      rw [Real.norm_eq_abs]\n      exact le_abs_self _".encode()
    newblock="    Eventually.of_forall fun U => by\n      change v U ≤ ‖v U‖\n      rw [Real.norm_eq_abs]\n      exact le_abs_self _".encode()
    req(repaired.count(oldblock)==1 and repaired.splitlines()[89]==b"      rw [Real.norm_eq_abs]","R2 exact repair position")
    actual=Path(candidate["path"]).read_bytes()
    req(actual==repaired.replace(oldblock,newblock,1) and blob(actual)==candidate["blob"]==fail["new_source_blob"] and H(actual)==fail["new_source_sha256"],"R2 exact one-line insertion")
    write("r1-obstruction-replay.json",{"verified":True,"head":fail["head"],"run":fail["run"],"artifact":fail["artifact"],"zip_sha256":fail["zip_sha256"],"old_source_blob":fail["source_blob"],"new_source_blob":fail["new_source_blob"],"new_source_sha256":fail["new_source_sha256"],"terminal_declarations":8,"standard_rows":6,"errors":1,"repair_line":90,"direct_called":False,"parent_nested_exact":4})
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":39,"nested_crc":8,"shared_nested_exact":7,"draft_changed_lines":lin["changed_lines"]})
    write("publication-receipt.json",{"canonical":p["baseline_commit"],"run":pub["publication_run"],"success":True,"cache_validation":wr["cache_validation"],"publication_zip_sha256":pub["publication_zip_sha256"],"parent_source_blob":par["source_blob"]})

elif sys.argv[1]=="prebuild":
    hist=json.loads((d/"parent-history-receipt.json").read_text())
    req(hist["canonical"]==p["baseline_commit"] and hist["actual_archive_checked"] is True,"history missing")
    ml=Path(".lake/packages/mathlib")
    req(git("-C",str(ml),"rev-parse","HEAD")==cfg["mathlib_api"]["commit"],"mathlib commit")
    for n,b in cfg["mathlib_api"]["files"].items():
        req(git("-C",str(ml),"hash-object",n)==b,"mathlib API "+n)
    req(not Path("codeai_candidates").exists(),"candidate already materialized")
    cmd=cfg["explicit_build"]["command"]
    req(cmd==["lake","build"]+["+"+n for n in p["imports"]],"explicit import targets")
    o=Path(".lake/build/lib/lean")/(p["imports"][0].replace(".","/")+".olean")
    before=o.read_bytes()
    req(H(before)==par["parent_olean_sha256"],"restored published parent olean exact hash")
    probe=d/"BAYBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
    with (d/"parent-before-prebuild.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    pre=(d/"parent-before-prebuild.log").read_text()
    req(clean(pre) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",pre) and axioms(pre)==expected and o.read_bytes()==before,"published parent axiom inventory")
    with (d/"canonical-dependency-prebuild.log").open("w") as f:
        subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,check=True,timeout=10800)
    log=(d/"canonical-dependency-prebuild.log").read_bytes()
    req(b"Build completed successfully" in log and not Path("codeai_candidates").exists(),"prebuild incomplete")
    req(git("rev-parse","HEAD:MGAP4D")==p["baseline_mgap4d_tree"] and git("hash-object",str(parent))==par["source_blob"],"canonical math tree/parent changed")
    subprocess.run(["git","diff","--exit-code"],check=True)
    after=o.read_bytes()
    with (d/"parent-after-prebuild.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    post=(d/"parent-after-prebuild.log").read_text()
    req(clean(post) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",post) and axioms(post)==expected and o.read_bytes()==after,"fresh parent axiom inventory")
    write("bay-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
else:
    raise RuntimeError("unknown stage")
