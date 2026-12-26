#!/usr/bin/env python3
"""Bind exact BHO publication, certified source, archived lineage, and reobserve 17 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bho-exact-parent-gate"})
    with urllib.request.urlopen(q,timeout=120) as x: return json.load(x)
def archive(laber,aid,digest,run):
    meta=api("/actions/artifacts/"+str(aid))
    req(not meta["expired"] and meta["digest"]=="sha256:"+digest and meta["workflow_run"]["id"]==run and meta["workflow_run"]["head_sha"]==api("/actions/runs/"+str(run))["head_sha"],"artifact origin "+laber)
    path=d/(laber+".zip")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","300","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(aid)+"/zip","-o",str(path)],check=True)
    raw=path.read_bytes()
    req(H(raw)==digest and len(raw)==meta["size_in_bytes"],"artifact bytes "+laber)
    z=zipfile.ZipFile(io.BytesIO(raw))
    req(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"archive integrity "+laber)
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
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve full lane evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve full lane evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("bho-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bho-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bho-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bho-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    sys.path.insert(0,str(Path("scripts").resolve()))
    import lean_paired_r14 as pair
    artifacts=par["artifacts"]
    def fetch(aid):
        meta=artifacts[str(aid)]
        return archive("bho-"+str(aid),aid,meta["digest"][7:],meta["run"])
    with fetch(par["receipt_id"]) as rz:
        raw=rz.read("paired-receipt.json")
        ir=json.loads(raw)
        req(H(raw)==par["independent_receipt_sha256"] and ir["independent_ci_success"] is True and ir["benchmark"] is False and ir["policy"]==ir["head"]==par["sandbox_head"] and ir["run"]==par["sandbox_run"] and ir["root"]==par["math_root"] and ir["source_blob"]==par["source_blob"],"paired parent binding")
    job_ok(ir["run"],par["comparison_job"],None,["Compare exact source, ordered audits, runner identities and archive digests"])
    packraw=subprocess.check_output(["git","show",ir["head"]+":diagnostics/pz37bho/path-r4-v1/pack-r4.json"])
    pp=json.loads(packraw)
    gg,=pp["groups"]
    cc,=gg["candidates"]
    req(cc["blob"]==par["source_blob"] and pp["baseline_commit"]==ir["root"] and pp["codeai_repair"]["required_versions"]==pair.VERSIONS,"parent pack")
    spec=(packraw,pp,gg,cc,parent.read_bytes())
    for lane,l in ir["lanes"].items():
        req(l["runner_id"]==par[lane+"_runner"] and l["id"]==par[lane+"_job"] and l["artifact"]==par[lane+"_artifact"] and l["audit"]["axioms"]==expected,"runner identity and axioms")
        with fetch(l["artifact"]) as z:
            req(all(l[k]==v for k,v in pair.check(z,spec,ir["head"]).items()),"R14 full archive verification")
    pair.compare(ir["lanes"]["sandbox"],ir["lanes"]["independent"])
    with fetch(par["log_id"]) as z:
        log=z.read("lean-fast.log")
        req(H(log)==par["log_sha256"] and axioms(log.decode())==expected and b"Build completed successfully" in log and b"Lean forbidden-token audit passed" in log,"formal log")
    candidate=p["groups"][0]["candidates"][0]
    srcbytes=Path(candidate["path"]).read_bytes()
    req(re.findall(rb"(?m)^set_option quotPrecheck (.*)",srcbytes)==[b"false",b"true"]*5 and "set_option quotPrecheck false\nlocal notation \"OnJ\" => (fun (A : EdgesJ) (F : FlowI) => ∀ u v : Ix, (u,v) ∉ A → F u v = 0)\nlocal notation \"GapJ\" => (fun (A : EdgesJ) (c : ℝ) =>\n  ∀ f : PotJ, c * NormJ (GradJ A f) ≤ SqJ (LapJ A f))\nset_option quotPrecheck true".encode() in srcbytes and all(s.encode() in srcbytes for s in ["set_option quotPrecheck false\nlocal notation \"DistX\" => (fun (l i : GridX) =>\n  (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))\nset_option quotPrecheck true","set_option quotPrecheck false\nlocal notation \"NearX\" => (fun (μ : Measure Cfg) (M a C u : ℝ) =>\n  ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),\n    M = (∑ n ∈ t, TermX μ (Prod.fst (p n)) (Prod.snd (p n)) (w n)) + R ∧\n    (∀ q, 0 ≤ L q) ∧\n    (∀ q : KeysX, MeasurePreserving (SwapV (Prod.fst q) (Prod.snd q)) μ μ ∧\n      ∃ g : Cfg → ℝ, (∀ U, g (SwapV (Prod.fst q) (Prod.snd q) U) = g U) ∧\n        ∀ U, |(GroupX t p w q) U - g U| ≤ a*(L q*u)) ∧\n    |R| ≤ a*H*u ∧ 12*(∑ q, L q) + H ≤ C)\nset_option quotPrecheck true","set_option quotPrecheck false\nlocal notation \"RowX\" => (fun (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX) (a m : ℝ) =>\n  ∑ l ∈ s, a^3 * Real.exp ((m/2*a)*DistX l i) * |∑ k ∈ s, if b k = l then F k else 0|)\nset_option quotPrecheck true"]) and "set_option quotPrecheck false\nlocal notation \"GoodV\" => (fun (D : Finset IE) (T : Cfg → Cfg) =>\n  Continuous T ∧ ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),\n    MeasurePreserving S (HaarU D) (HaarU D) ∧ ∀ x, T (Patch D A x) = Patch D A (S x))\nset_option quotPrecheck true\n".encode() in srcbytes and blob(srcbytes)==candidate["blob"],"exact source binding")
    statements=lambda b: re.findall(rb"(?ms)^theorem .*? :=(?: by)?\n",b)
    notation=lambda b: sorted(x.strip() for x in re.findall(rb"(?ms)^local notation .*?(?=^local notation |^set_option |^theorem |^open |^end |\Z)",b))
    earlier=[[1,"a92e400221caaa344ef12174ad829379268d94b9",51887342618,[["sandbox",160420492377,17888990657,"d53a99f225d345fcf315feb976e58c752c5d14df5796066d1680dbffe06d3065","bc1a92300cb19cde0d601d38881aad3614567f8fbb622eb5f6a3065ad8cab5ab"],["independent",160420492624,17888002998,"d6c183f84694db48894f9474b5e43199ff96956a331ca69e1f4ed7c225abc883","bc1a92300cb19cde0d601d38881aad3614567f8fbb622eb5f6a3065ad8cab5ab"]]],[2,"85a16963f90e18046017023a85711f7b6fe4c768",51888663930,[["sandbox",160424686242,17889148188,"e32a09e1e0272a83cc79174edf962a416584db5a64610adebe8218ed46abd819","7ef9c67bba9819487cc7024ffc1d6792c2a7d4db222f11a54f7e17e495cac5f3"],["independent",160424685948,17888633744,"0a04e28057753fc5035c07fad2e14a9a4d6cfeeac2a1664faabd120b5faacb49","d479d3b7749b8a66afd6664bb8497af059c34fc9ffc3272be1e85fe7cf9c3738"]]],[3,"6cd5a683d0718ad7a950b4ee2d9ecd5ea1cb62e3",51889916209,[["sandbox",160428685899,17889019162,"6b23b2b20eb882075bc9ed3d1d3c2b00b2382c920451d0d4c3c1d7ded09e8ac8","6d787aa25e67c4a4315b001d6adc073973b100ecf48fd15ed76fa17b8e342f47"],["independent",160428685698,17889359418,"31297bdda0bfc0a15dff77a105e0011dbfdddc0c819157c24807e1682af12d6e","6d787aa25e67c4a4315b001d6adc073973b100ecf48fd15ed76fa17b8e342f47"]]],[4,"74b484404f0baab8890d5a87b317c36052ac0528",51891160691,[["sandbox",160432683500,17890361069,"82a4af1b3ecf6ebc635eb7bbebeb5f641d95dbebd14f1bc5f2276ecab87351d0","eb5a445a9aaf14a61d2d507a93c2a1ff5aab5ee263cda1b432b609db3607863f"],["independent",160432683592,17890945294,"0eaaffce5a853589ecfb0371f2616926b99d4abad56aeb1f125dae0f43c1ae25","eb5a445a9aaf14a61d2d507a93c2a1ff5aab5ee263cda1b432b609db3607863f"]]]]
    for revision,oldhead,run,prior in earlier:
        root=oldhead+f":diagnostics/pz37bhp/path-r{revision}-v1/"
        old=subprocess.check_output(["git","show",root+"candidate.lean.txt"])
        oldpack=subprocess.check_output(["git","show",root+f"pack-r{revision}.json"])
        normalized=old
        tail=statements(srcbytes)[16:] if revision==1 else []
        req(len(tail)==(2 if revision==1 else 0) and (not tail or [x.split()[1] for x in tail]==[b'p4Q2PZ37BHP_surface',b'p4Q2PZ37BHP_chains']),"only two appended declarations")
        req(len(statements(old))+len(tail)==len(p["groups"][0]["declarations"]) and statements(normalized)+tail==statements(srcbytes),"unchanged BHP statements")
        req(notation(normalized)==notation(srcbytes),"match all notation")
        req(blob(old)==json.loads(oldpack)["groups"][0]["candidates"][0]["blob"] and json.loads(oldpack)["baseline_commit"]==p["baseline_commit"],"repair root")
        rr=api("/actions/runs/"+str(run))
        req(rr["head_sha"]==oldhead and rr["conclusion"]=="failure","failed run")
        lanes={}
        for lane,job,aid,digest,errorhash in prior:
            jj=api("/actions/jobs/"+str(job))
            req(jj["run_id"]==run and jj["name"].endswith("R14 "+lane) and jj["conclusion"]==("success" if revision==4 else "failure"),"archived lane")
            label=f"bhp-r{revision}-"+lane
            with archive(label,aid,digest,run) as z:
                req(z.read("fixed-head.txt").decode().strip()==oldhead and z.read("fixed-pack.json")==oldpack,"prior binding")
                prefix=f"BHP/BHPR{revision}A0/"
                if errorhash:
                    req(z.read(prefix+"Candidate.lean")==old,"failed source")
                    err=z.read(prefix+"full-source-evaluation.json")
                    req(H(err)==errorhash,"bound Lean evaluation")
                lanes[lane]=dict(job=job,artifact=aid,archive_sha256=digest,diagnostic_sha256=errorhash,files={n:H(z.read(n)) for n in z.namelist()})
            (d/(label+".zip")).unlink()
        if revision==4:
            bad=api("/actions/jobs/160436190975")
            req(bad["run_id"]==run and bad["conclusion"]=="failure" and old==srcbytes,"receipt-only failure, identical source")
        write(("bhp-original-r1-extension.json" if revision==1 else f"bhp-r{revision-1}-repair.json"),dict(original_round=revision,full_inventory_round=revision-1,run=run,head=oldhead,lanes=lanes,statements_preserved=len(statements(old)),notation_definitions_preserved=True,old_blob=blob(old),new_blob=blob(srcbytes)))
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"paired_verified":True,"failure_archives":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bho-*.zip")})
    for path in d.glob("bho-*.zip"): path.unlink()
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
    probe=d/"BHOBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bho-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BHPSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bhp-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bhp-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bhp-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")