#!/usr/bin/env python3
"""Bind exact BCN publication, certified source, archived lineage, and reobserve seven declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bcn-r1-exact-parent-gate"})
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
    with archive("bcn-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bcn-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bcn-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bcn-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bcn-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bcn-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==34,"sandbox archive coverage")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BCN.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))=={"bcn-r1.zip","bcn-r2.zip"},"parent nested")
        szrep2=sz.read("bcn-r2-repair.json")
        szrep1=sz.read("bcn-r1-repair.json")
        with archive("bcn-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bcn-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==37 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BCN_R3_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==7,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BCN.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r3.zip")== (d/"bcn-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==3 and set(nested)=={"sandbox-r3.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            nested_blobs={n:iz.read(n) for n in nested}
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r3.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    candidate=p["groups"][0]["candidates"][0]
    new=parent.read_bytes()
    prior=api("/actions/runs/50042910422")
    req(prior["head_sha"]=="a1cffc46c06dcb5c0a7205b8cdca41c917f25844" and prior["conclusion"]=="success","BCN R2 Sandbox success")
    with archive("bcn-r2",17111070809,"174e505fd79fd8fdcc7d73d82d05ef9c57add5c86329d6f95b969c1e2ca9f3c2",50042910422) as z:
        old=z.read("BCN/BCNR2A0/Candidate.lean")
        diag=json.loads(z.read("BCN/BCNR2A0/full-source-evaluation.json"))["all_diagnostics"]
        req(not diag and len(z.namelist())==32 and (d/"bcn-r2.zip").stat().st_size==1778749 and H(old)=="b1b7aae7d4d69513e3097878b127173b77e859ca22b38fdf26550d5be0c619d4" and H(new)=="ad2ed6900ac3e3b90cface2a8230e55744d1ffcf064c4a12134b1113217a03b1" and len(statements(old))==7 and old.split()==new.split() and [x.split() for x in statements(old)]==[x.split() for x in statements(new)],"R2 failure and statement equality")
        formal=api("/actions/jobs/154279921233")
        req(formal["run_id"]==50045953960 and formal["head_sha"]=="b7d46a3e72027e04b4e3c2219e4d9b755aa919df" and formal["conclusion"]=="failure" and any(s["name"]=="Preflight changed Lean static audit" and s["conclusion"]=="failure" for s in formal["steps"]),"R2 formal preflight")
        req(z.read("GREEN/BCN.lean")==old and len(new.split(b"theorem p4Q2PZ37BCN_joint")[1].split(b" := by")[0].splitlines())<30,"joint header and certified candidate")
        with archive("bcn-r2-independent",17110842727,"fb21774738292fc562880a348cde4f8929afc5111b5787af10647f508bbcc60a",50044268479) as ii:
            req(ii.read("GREEN/BCN.lean")==old and ii.read("sandbox-r2.zip")== (d/"bcn-r2.zip").read_bytes() and H(ii.read("independent-receipt.json"))=="f5e2c5daf843f395ff2d6f6ec7690f4b1a848e0518dc83c3ca65984da0412d1c","R2 independent")
        (d/"bcn-r2-independent.zip").unlink()
        diag=[{"pr":7980,"job":154279921233,"run":50045953960,"error":"declaration header has no nearby `:=` or `where` in the next 30 lines","repair":"only line wrapping in joint header","independent_artifact":17110842727}]
        req((d/"bcn-r2.zip").read_bytes()==nested_blobs["bcn-r2.zip"] and json.loads(szrep2)=={"archive_sha256":H((d/"bcn-r2.zip").read_bytes()),"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag},"repair binding")
        new=old
    prior=api("/actions/runs/50041747000")
    req(prior["head_sha"]=="2856d11f785aba9cbcb00a7d0bc2016e91b1a064" and prior["conclusion"]=="failure","BCN R1 failure")
    with archive("bcn-r1",17109872370,"66338ee992b7ac612aafd4979f3c4a9548edfb6ebf7a600b877ef3f1d9f5b4fc",50041747000) as z:
        old=z.read("BCN/BCNR1A0/Candidate.lean")
        diag=json.loads(z.read("BCN/BCNR1A0/full-source-evaluation.json"))["all_diagnostics"]
        req(diag and len(z.namelist())==26 and (d/"bcn-r1.zip").stat().st_size==253317 and H(old)=="f41780078b6a18d638b527061eefd2b4126b524b213dc96681307f02f7d39ae5" and H(new)=="b1b7aae7d4d69513e3097878b127173b77e859ca22b38fdf26550d5be0c619d4" and len(statements(old))==7 and statements(old)==statements(new),"R1 failure and statement equality")
        req((d/"bcn-r1.zip").read_bytes()==nested_blobs["bcn-r1.zip"] and json.loads(szrep1)=={"archive_sha256":H((d/"bcn-r1.zip").read_bytes()),"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag},"repair binding")
        new=old
    new=Path(candidate["path"]).read_bytes()
    prior=api("/actions/runs/50054607584")
    req(prior["head_sha"]=="87de10c1714c2f69411d61697c6a63eaf062c9e9" and prior["conclusion"]=="failure","BCO R2 failure")
    with archive("bco-r2",17118032021,"a682a4eaaa1707592e83b7cec0348b46cec4c3fff7f2fb9387c5cd9c31cf200b",50054607584) as z:
        old=z.read("BCO/BCOR2A0/Candidate.lean")
        diag=json.loads(z.read("BCO/BCOR2A0/full-source-evaluation.json"))["all_diagnostics"]
        req(diag and len(z.namelist())==29 and (d/"bco-r2.zip").stat().st_size==523024 and H(old)=="ff2f863ba23ce35412e9d776af2fe3d8611d2eaba2782c00cbf42d4fbad14c44" and H(new)=="4e0d6b701cf1d286172d3df1cd025ff28b7c214befd8d1c5a942f154fcba24ce" and len(statements(old))==7 and statements(old)==statements(new),"R2 failure and statement equality")
        write("bco-r2-repair.json",{"archive_sha256":H((d/"bco-r2.zip").read_bytes()),"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag})
        new=old
    prior=api("/actions/runs/50052946716")
    req(prior["head_sha"]=="0f592eddc3860638fb7b41ed0bd1848287a0e4f8" and prior["conclusion"]=="failure","BCO R1 failure")
    with archive("bco-r1",17116761158,"224b9bf1657e94944627ff398eb9678086e4fbe7fb29de7aefd1b0ccd722f0d2",50052946716) as z:
        old=z.read("BCO/BCOR1A0/Candidate.lean")
        diag=json.loads(z.read("BCO/BCOR1A0/full-source-evaluation.json"))["all_diagnostics"]
        req(diag and len(z.namelist())==26 and (d/"bco-r1.zip").stat().st_size==267446 and H(old)=="88aad3d5f8ab4e0a98beb9b4169570c68076c7064f78006aab04a8bf2277765e" and H(new)=="ff2f863ba23ce35412e9d776af2fe3d8611d2eaba2782c00cbf42d4fbad14c44" and len(statements(old))==7 and statements(old)==statements(new),"R1 failure and statement equality")
        write("bco-r1-repair.json",{"archive_sha256":H((d/"bco-r1.zip").read_bytes()),"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag})
        new=old
    req(blob(Path(candidate["path"]).read_bytes())==candidate["blob"],"candidate blob")
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":37,"nested_crc":3,"shared_nested_exact":2})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bcn-*.zip")})
    for path in d.glob("bcn-*.zip"): path.unlink()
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
    probe=d/"BCNBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bcn-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BCOSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bco-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bco-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bco-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")
