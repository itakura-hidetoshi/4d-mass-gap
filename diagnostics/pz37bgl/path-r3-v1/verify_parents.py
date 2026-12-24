#!/usr/bin/env python3
"""Bind exact BGK publication, certified source, archived lineage, and reobserve 11 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bgk-exact-parent-gate"})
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
    with archive("bgk-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bgk-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bgk-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bgk-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    sys.path.insert(0,str(Path("scripts").resolve()))
    import lean_paired_r14 as pair
    artifacts=par["artifacts"]
    def fetch(aid):
        meta=artifacts[str(aid)]
        return archive("bgk-"+str(aid),aid,meta["digest"][7:],meta["run"])
    with fetch(par["receipt_id"]) as rz:
        raw=rz.read("paired-receipt.json")
        ir=json.loads(raw)
        req(H(raw)==par["independent_receipt_sha256"] and ir["independent_ci_success"] is True and ir["benchmark"] is False and ir["policy"]==ir["head"]==par["sandbox_head"] and ir["run"]==par["sandbox_run"] and ir["root"]==par["math_root"] and ir["source_blob"]==par["source_blob"],"paired parent binding")
    job_ok(ir["run"],par["comparison_job"],None,["Compare exact source, ordered audits, runner identities and archive digests"])
    packraw=subprocess.check_output(["git","show",ir["head"]+":diagnostics/pz37bgk/path-r4-v1/pack-r4.json"])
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
    req(re.findall(rb"(?m)^set_option quotPrecheck (.*)",srcbytes)==[b"false",b"true"]*0 and blob(srcbytes)==candidate["blob"],"exact source binding")
    statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
    notation=lambda b: sorted(x.strip() for x in re.findall(rb"(?ms)^local notation .*?(?=^local notation |^set_option |^theorem |^open |^end |\Z)",b))
    earlier=[[1,"3a889b6e648d56ef8d7239097edd7cc2fbbd040e",51571037936,[["independent",159389535007,17762940213,"74894a5396ed90f68de3f925889797852285917747089ca42edb75fbe06a3802","8c7e88e929d7238b5a918e058ba51bec98b9986b7d0505d4db387a5f85a1038e"],["sandbox",159389534284,17762670737,"6bf5f9e186d3ea96d0e086f7c664a3864aa2dfa596bbb04bb8d17f634b416644","8c7e88e929d7238b5a918e058ba51bec98b9986b7d0505d4db387a5f85a1038e"]]],[2,"00ddb58106f3929088f369872b94428952095b16",51572550069,[["independent",159394525842,17762764443,"ec1c5ab96d893566de9184e14b3542f3c431559c59058b7548e8cf53f45a7326","e91da38821f2e3e489242a8372f1effee0fda4e9c0c3cc7e285aa59cd30124e5"],["sandbox",159394525455,17762764063,"f561a89d879920403af01084764d6fa300f7ed81be1e4a510b454ee7e03aaa50","e91da38821f2e3e489242a8372f1effee0fda4e9c0c3cc7e285aa59cd30124e5"]]]]
    for revision,oldhead,run,prior in earlier:
        root=oldhead+f":diagnostics/pz37bgl/path-r{revision}-v1/"
        old=subprocess.check_output(["git","show",root+"candidate.lean.txt"])
        oldpack=subprocess.check_output(["git","show",root+f"pack-r{revision}.json"])
        req(len(statements(old))==14 and statements(old)==statements(srcbytes),"unchanged BGL statements")
        normalized=old
        if revision==1: normalized=old.replace("local notation \"Put\" => (fun (U : Cfg) (e : IE) (y : G) (f : IE) => if f = e then y else U f)\nlocal notation \"Chart\" => (fun (e : IE) (p : Ix → IP) (j : Ix → Fin 4) =>\n  Function.Injective p ∧ Finset.image p Finset.univ = Inc {e} ∧ ∀ i, IR (p i) (j i) = e)\nlocal notation \"Stap\" => (fun (U : Cfg) (p : IP) (j : Fin 4) =>\n  if j = 0 then U (IR p 1) * (U (IR p 2))⁻¹ * (U (IR p 3))⁻¹\n  else if j = 1 then (U (IR p 2))⁻¹ * (U (IR p 3))⁻¹ * U (IR p 0)\n  else if j = 2 then (U (IR p 1))⁻¹ * (U (IR p 0))⁻¹ * U (IR p 3)\n  else U (IR p 2) * (U (IR p 1))⁻¹ * (U (IR p 0))⁻¹)\n".encode(),"local notation \"Put\" => (fun (U : Cfg) (e : IE) (y : G) (f : IE) => ite (f = e) y (U f))\nlocal notation \"Chart\" => (fun (e : IE) (p : Ix → IP) (j : Ix → Fin 4) =>\n  Function.Injective p ∧ Finset.image p Finset.univ = Inc (Singleton.singleton e) ∧ ∀ i, IR (p i) (j i) = e)\nlocal notation \"Stap\" => (fun (U : Cfg) (p : IP) (j : Fin 4) =>\n  ite (j = 0) (U (IR p 1) * (U (IR p 2))⁻¹ * (U (IR p 3))⁻¹)\n    (ite (j = 1) ((U (IR p 2))⁻¹ * (U (IR p 3))⁻¹ * U (IR p 0))\n    (ite (j = 2) ((U (IR p 1))⁻¹ * (U (IR p 0))⁻¹ * U (IR p 3))\n    (U (IR p 2) * (U (IR p 1))⁻¹ * (U (IR p 0))⁻¹))))\n".encode())
        if revision<=2: normalized=normalized.replace("∀ i, IR (p i) (j i) = e".encode(),"(fun i : Ix => IR (p i) (j i)) = (fun _i : Ix => e)".encode())
        req(notation(normalized)==notation(srcbytes),"unchanged notation definitions")
        req(blob(old)==json.loads(oldpack)["groups"][0]["candidates"][0]["blob"] and json.loads(oldpack)["baseline_commit"]==p["baseline_commit"],"repair root")
        rr=api("/actions/runs/"+str(run))
        req(rr["head_sha"]==oldhead and rr["conclusion"]=="failure","failed run")
        lanes={}
        for lane,job,aid,digest,errorhash in prior:
            jj=api("/actions/jobs/"+str(job))
            req(jj["run_id"]==run and jj["name"].endswith("R14 "+lane) and jj["conclusion"]=="failure","archived lane")
            label=f"bgl-r{revision}-"+lane
            with archive(label,aid,digest,run) as z:
                req(z.read("fixed-head.txt").decode().strip()==oldhead and z.read("fixed-pack.json")==oldpack,"prior binding")
                prefix=f"BGL/BGLR{revision}A0/"
                if errorhash:
                    req(z.read(prefix+"Candidate.lean")==old,"failed source")
                    err=z.read(prefix+"full-source-evaluation.json")
                    req(H(err)==errorhash and json.loads(err)["all_diagnostics"],"bound Lean diagnostics")
                lanes[lane]=dict(job=job,artifact=aid,archive_sha256=digest,diagnostic_sha256=errorhash,files={n:H(z.read(n)) for n in z.namelist()})
            (d/(label+".zip")).unlink()
        write(f"bgl-r{revision}-repair.json",dict(run=run,head=oldhead,lanes=lanes,statements_preserved=14,explicit_ite_singleton=(revision==1),chart_funext=(revision<=2),notation_definitions_preserved_up_to_funext=True,wilson_statement_preserved=True,old_blob=blob(old),new_blob=blob(srcbytes)))
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"paired_verified":True,"failure_archives":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bgk-*.zip")})
    for path in d.glob("bgk-*.zip"): path.unlink()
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
    probe=d/"BGKBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bgk-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BGLSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bgl-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bgl-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bgl-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")
