#!/usr/bin/env python3
"""Bind exact BGQ publication, certified source, archived lineage, and reobserve 15 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bgq-exact-parent-gate"})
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
    with archive("bgq-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bgq-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bgq-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bgq-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    sys.path.insert(0,str(Path("scripts").resolve()))
    import lean_paired_r14 as pair
    artifacts=par["artifacts"]
    def fetch(aid):
        meta=artifacts[str(aid)]
        return archive("bgq-"+str(aid),aid,meta["digest"][7:],meta["run"])
    with fetch(par["receipt_id"]) as rz:
        raw=rz.read("paired-receipt.json")
        ir=json.loads(raw)
        req(H(raw)==par["independent_receipt_sha256"] and ir["independent_ci_success"] is True and ir["benchmark"] is False and ir["policy"]==ir["head"]==par["sandbox_head"] and ir["run"]==par["sandbox_run"] and ir["root"]==par["math_root"] and ir["source_blob"]==par["source_blob"],"paired parent binding")
    job_ok(ir["run"],par["comparison_job"],None,["Compare exact source, ordered audits, runner identities and archive digests"])
    packraw=subprocess.check_output(["git","show",ir["head"]+":diagnostics/pz37bgq/path-r4-v1/pack-r4.json"])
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
    earlier=[[1,"b76f8dc875fa54d3c5feb9cbfd84f10969986a58",51662721335,[["sandbox",159695653431,17799373772,"4435a3ce1ae7f9ad4fcfe3300631a543ae77203e742bdddb5b1126118f5113fc",""],["independent",159695652983,17799329041,"b6d8ec8d728a251c90ef4f2ea1b3bdd2a93bf7bd5da8a34438959af934ed3653",""]]],[2,"5106908903bfa2e91c01db85022d2c22acf61b0c",51662971183,[["sandbox",159696472129,17802385190,"eaee2573650331b1a424f214cd2c369b7216c5faf3bcfd9a76c1eaa000cbdfb6","fb359ba557c7abcc494fd348f3c8f7e62aaab14938b97c66d48771bd177d1413"],["independent",159696471822,17801281376,"c8114eb48ce5da4c986c4ca715d4ca0ed443e8774d8534ca42d8d9f3acf313cd","fb359ba557c7abcc494fd348f3c8f7e62aaab14938b97c66d48771bd177d1413"]]],[3,"3fb27e64a39a311f0e9f00cf475a8e5030d131f9",51668202699,[["sandbox",159713786255,17802995095,"2f458b6e40fb56d5a8b6a5dd347d1bfa79f54b52525f21bcdb2670512af51e2b","639edf1fe15f5435aa3d78dc160fc828ec7862fa5d843f1031a3ad5fef89633e"],["independent",159713786633,17802286635,"83f7e0999cb6ea339062fc5136fbfdad2fc62154dbe57d8fb5d33091b1947da5","639edf1fe15f5435aa3d78dc160fc828ec7862fa5d843f1031a3ad5fef89633e"]]],[4,"947d323bc26d069c47d2ae34a38a0bf425420e73",51670268507,[["independent",159720682304,17803150796,"a553c0e4420ea6231425168397299be78e9f6162d5045539445cbb7fa9b8be35","a61b9a357a90a78393215ef698f6b72b198f5f5711fa29cf79d5ec177cb1a447"],["sandbox",159720681913,17802906418,"46a0121ef6ea4f5a334823862e17527c5831eceabe37f1ab02fd71e0654cbc29","a61b9a357a90a78393215ef698f6b72b198f5f5711fa29cf79d5ec177cb1a447"]]]]
    for revision,oldhead,run,prior in earlier:
        root=oldhead+f":diagnostics/pz37bgr/path-r{revision}-v1/"
        old=subprocess.check_output(["git","show",root+"candidate.lean.txt"])
        oldpack=subprocess.check_output(["git","show",root+f"pack-r{revision}.json"])
        req(len(statements(old))==15 and statements(old)==statements(srcbytes),"unchanged BGR statements")
        normalized=old.replace("if c = true then x⁻¹ * y⁻¹ * z else x * y⁻¹ * z⁻¹".encode(),"ite (c = true) (x⁻¹ * y⁻¹ * z) (x * y⁻¹ * z⁻¹)".encode()).replace("(Foot r).image (fun l => (l.1 + x,l.2))".encode(),"Finset.image (fun l : IE => (Prod.fst l + x,Prod.snd l)) (Foot r)".encode())
        req(notation(normalized)==notation(srcbytes),"unchanged notation definitions")
        req(blob(old)==json.loads(oldpack)["groups"][0]["candidates"][0]["blob"] and json.loads(oldpack)["baseline_commit"]==p["baseline_commit"],"repair root")
        rr=api("/actions/runs/"+str(run))
        req(rr["head_sha"]==oldhead and rr["conclusion"]=="failure","failed run")
        lanes={}
        for lane,job,aid,digest,errorhash in prior:
            jj=api("/actions/jobs/"+str(job))
            req(jj["run_id"]==run and jj["name"].endswith("R14 "+lane) and jj["conclusion"]=="failure","archived lane")
            label=f"bgr-r{revision}-"+lane
            with archive(label,aid,digest,run) as z:
                req(z.read("fixed-head.txt").decode().strip()==oldhead and z.read("fixed-pack.json")==oldpack,"prior binding")
                prefix=f"BGR/BGRR{revision}A0/"
                if errorhash:
                    req(z.read(prefix+"Candidate.lean")==old,"failed source")
                    err=z.read(prefix+"full-source-evaluation.json")
                    req(H(err)==errorhash and json.loads(err)["all_diagnostics"],"bound Lean diagnostics")
                lanes[lane]=dict(job=job,artifact=aid,archive_sha256=digest,diagnostic_sha256=errorhash,files={n:H(z.read(n)) for n in z.namelist()})
            (d/(label+".zip")).unlink()
        write(f"bgr-r{revision}-repair.json",dict(run=run,head=oldhead,lanes=lanes,statements_preserved=15,notation_definitions_preserved=True,wilson_statement_preserved=True,old_blob=blob(old),new_blob=blob(srcbytes)))
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"paired_verified":True,"failure_archives":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bgq-*.zip")})
    for path in d.glob("bgq-*.zip"): path.unlink()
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
    probe=d/"BGQBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bgq-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BGRSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bgr-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bgr-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bgr-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")
