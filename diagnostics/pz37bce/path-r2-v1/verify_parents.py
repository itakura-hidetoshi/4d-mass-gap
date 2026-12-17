#!/usr/bin/env python3
"""Bind exact BCD publication, certified source, archived lineage, and reobserve seven declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bcd-r1-exact-parent-gate"})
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
    req(len(found)==1 and found[0]["conclusion"]=="success" and type(found[0]["runner_id"]) is int and found[0]["runner_id"]>0 and (runner is None or found[0]["runner_id"]==runner),"exact successful job "+str(job_id))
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
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Compare independent 7 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve complete Sandbox success or obstruction evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("bcd-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bcd-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bcd-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bcd-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bcd-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bcd-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==34,"sandbox archive coverage")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BCD.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))=={"bcd-r1.zip"},"parent nested")
        with archive("bcd-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bcd-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==37 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BCD_R2_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==7,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BCD.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r2.zip")== (d/"bcd-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==2 and set(nested)=={"sandbox-r2.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r2.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)

    fail=api("/actions/runs/49942328453")
    req(fail["head_sha"]=="9fd67bc28ef37c00eed680075f5179c38d18fee8" and fail["conclusion"]=="failure","BCD R1 origin")
    with archive("bcd-r1",17065192346,"9fcef499cf9658736acf26613160ce29f3766bcf4b0792c198f995c7e9904be5",49942328453) as z:
        old=z.read("BCD/BCDR1A0/Candidate.lean")
        new=parent.read_bytes()
        diag=z.read("BCD/BCDR1A0/full-source-evaluation.json")
        req(len(z.namelist())==28 and (d/"bcd-r1.zip").stat().st_size==250797 and H(old)=="ce78a632a8ea7f2a2b34b26c3e0610eb6ea234c7080b057322478ff86a79250b" and H(new)=="6e9368f022544c2a36c38c81c24616780545804a5f47764713b73eba58a74299" and statements(old)==statements(new) and len(statements(new))==7 and json.loads(diag)["all_diagnostics"],"exact repair, all statements preserved")
        write("bcd-r1-repair.json",{"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":json.loads(diag)["all_diagnostics"],"archive_sha256":"9fcef499cf9658736acf26613160ce29f3766bcf4b0792c198f995c7e9904be5"})


    fail=api("/actions/runs/49952415941")
    req(fail["head_sha"]=="6ccb94dcaee73efc21919143c44b1b3501a97ca4" and fail["conclusion"]=="failure","BCE R1 origin")
    with archive("bce-r1",17070695978,"e6599b33f618b4ea622e42ba4c09e41f88f128ce891321bfda527d7a661e6784",49952415941) as z:
        old=z.read("BCE/BCER1A0/Candidate.lean")
        new=Path(p["groups"][0]["candidates"][0]["path"]).read_bytes()
        diag=z.read("BCE/BCER1A0/full-source-evaluation.json")
        req(len(z.namelist())==27 and (d/"bce-r1.zip").stat().st_size==249876 and H(old)=="69ad1a506263949857b49988a979762b6ea01b468a09325f1c38fcdcf0e56558" and H(new)=="eb008f1eccf76be87e8582f99ff38b19cff3a3c555b3c4a2e947919b77a6d410" and statements(old)==statements(new.replace("theorem p4Q2PZ37BCE_clustering (beta : ℝ) (hb : |beta| ≤ 1/6912) :\n    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs)\n      (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),\n      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧\n      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧\n      DenseRange (fun f : D => I2[μ] f.val) ∧\n      (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧\n      (∀ s t, T (s+t) = T s * T t) ∧\n      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal,\n        ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤\n          (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧\n      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧\n      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),\n        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →\n        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop\n          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧\n      (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ -\n        (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧\n      ∀ (J F : Finset IE) (f g : D)\n    (_hl : Local J f.val) (_hlg : Local F g.val) (a b : ℝ) (_ha : 0 ≤ a) (_hb' : 0 ≤ b)\n    (_hf : ∀ U, |f.val U| ≤ a) (_hgb : ∀ U, |g.val U| ≤ b) (t : NNReal)\n    (k : ℕ) (_hk : 0 < k) (_hd : Disjoint (Ball F (k-1)) J),\n        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -\n        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *\n      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ))".encode(),"theorem p4Q2PZ37BCE_clustering (beta : ℝ) (hb : |beta| ≤ 1/6912) :\n    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs)\n      (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),\n      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧\n      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧\n      DenseRange (fun f : D => I2[μ] f.val) ∧\n      (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧\n      (∀ s t, T (s+t) = T s * T t) ∧\n      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal,\n        ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤\n          (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧\n      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧\n      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),\n        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →\n        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop\n          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧\n      (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ -\n        (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧\n      ∀ (J F : Finset IE) (f g : D)\n    (hl : Local J f.val) (hlg : Local F g.val) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)\n    (hf : ∀ U, |f.val U| ≤ a) (hgb : ∀ U, |g.val U| ≤ b) (t : NNReal)\n    (k : ℕ) (hk : 0 < k) (hd : Disjoint (Ball F (k-1)) J),\n        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -\n        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *\n      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ))".encode())) and len(statements(new))==7 and json.loads(diag)["all_diagnostics"],"exact repair, all statements preserved")
        write("bce-r1-repair.json",{"binder_alpha_renaming_only":True,"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":json.loads(diag)["all_diagnostics"],"archive_sha256":"e6599b33f618b4ea622e42ba4c09e41f88f128ce891321bfda527d7a661e6784"})

    candidate=p["groups"][0]["candidates"][0]
    req(blob(Path(candidate["path"]).read_bytes())==candidate["blob"],"candidate blob")
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":37,"nested_crc":2,"shared_nested_exact":1})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bcd-*.zip")})
    for path in d.glob("bcd-*.zip"): path.unlink()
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
    probe=d/"BCDBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bcd-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BCESupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bce-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bce-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bce-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")
