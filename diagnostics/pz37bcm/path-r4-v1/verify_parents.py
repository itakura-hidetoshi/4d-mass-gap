#!/usr/bin/env python3
"""Bind exact BCL publication, certified source, archived lineage, and reobserve seven declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bcl-r1-exact-parent-gate"})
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
    previous=cfg["preflight_failure"]
    prev=api("/actions/jobs/"+str(previous["job"]))
    req(prev["run_id"]==previous["run"] and prev["head_sha"]==previous["head"] and prev["conclusion"]=="failure" and any(s["name"]=="Exact root, fixed candidate and source preflight" and s["conclusion"]=="failure" for s in prev["steps"]),"R1 preflight failure")
    first=subprocess.check_output(["git","show",previous["head"]+":diagnostics/pz37bcm/path-r1-v1/candidate.lean.txt"]) if subprocess.run(["git","cat-file","-e",previous["head"]],stderr=subprocess.DEVNULL).returncode==0 else __import__("base64").b64decode(api("/contents/diagnostics/pz37bcm/path-r1-v1/candidate.lean.txt?ref="+previous["head"])["content"])
    req(H(first)==previous["source_sha256"] and len(re.findall(rb"(?ms)^theorem .*? := by",first))==7 and re.findall(rb"(?ms)^theorem .*? := by",first)==re.findall(rb"(?ms)^theorem .*? := by",Path(p["groups"][0]["candidates"][0]["path"]).read_bytes()),"R1 statements")
    write("bcm-preflight-failure.json",previous)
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
    with archive("bcl-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bcl-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bcl-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bcl-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bcl-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bcl-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==34,"sandbox archive coverage")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BCL.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))=={"bcl-r1.zip","bcl-r2.zip"},"parent nested")
        szrep2=sz.read("bcl-r2-repair.json")
        szrep1=sz.read("bcl-r1-repair.json")
        with archive("bcl-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bcl-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==37 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BCL_R3_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==7,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BCL.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r3.zip")== (d/"bcl-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==3 and set(nested)=={"sandbox-r3.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            nested_blobs={n:iz.read(n) for n in nested}
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r3.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    candidate=p["groups"][0]["candidates"][0]
    failure=api("/actions/runs/50017492952")
    req(failure["conclusion"]=="failure" and failure["head_sha"]=="4973e2db16ec21744a97e3cf56dc8892b55d4492","BCL r2 origin")
    digest="4a49ea148a2ac34a59cc9926c347f29e0092933f31cf249ef955c171628e6364"
    with archive("bcl-r2",17099490841,digest,50017492952) as z:
        old=z.read("BCL/BCLR2A0/Candidate.lean")
        z2source=old
        new=parent.read_bytes()
        diag=json.loads(z.read("BCL/BCLR2A0/full-source-evaluation.json"))["all_diagnostics"]
        req(diag and len(z.namelist())==28 and (d/"bcl-r2.zip").stat().st_size==508520 and H(old)=="182107433646458aaf39afa4d5abf9be2395ce5c6f1cd225bf331272ad058da6" and H(new)=="247b96479b7d78211d63b14dfc52b6072490f7c7bd6d4c28f158454508a2a538" and len(statements(old))==7 and statements(old)==statements(new),"exact r2 repair, all statements preserved")
        req((d/"bcl-r2.zip").read_bytes()==nested_blobs["bcl-r2.zip"] and json.loads(szrep2)=={"archive_sha256":digest,"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag},"parent repair record")
    failure=api("/actions/runs/50015823735")
    req(failure["conclusion"]=="failure" and failure["head_sha"]=="d695690e93aecff8c185e6bf24f2520f6d1233cb","BCL r1 origin")
    digest="239e202bef9201f2eb45c5c0676bf210762ed5371b2171cd15426de7423c3632"
    with archive("bcl-r1",17097897227,digest,50015823735) as z:
        old=z.read("BCL/BCLR1A0/Candidate.lean")
        z1source=old
        new=z2source
        diag=json.loads(z.read("BCL/BCLR1A0/full-source-evaluation.json"))["all_diagnostics"]
        req(diag and len(z.namelist())==26 and (d/"bcl-r1.zip").stat().st_size==254661 and H(old)=="e9c4c22e30394ed77084153547f651a990d7d48fa357796b257629d783a43d4e" and H(new)=="182107433646458aaf39afa4d5abf9be2395ce5c6f1cd225bf331272ad058da6" and len(statements(old))==7 and statements(old)==statements(new),"exact r1 repair, all statements preserved")
        req((d/"bcl-r1.zip").read_bytes()==nested_blobs["bcl-r1.zip"] and json.loads(szrep1)=={"archive_sha256":digest,"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag},"parent repair record")
    new=Path(candidate["path"]).read_bytes()
    prior=api("/actions/runs/50035377273")
    req(prior["head_sha"]=="6223468d1404888c1b2cf0640af1ffecfdeeb3a3" and prior["conclusion"]=="failure","BCM R3 failure")
    with archive("bcm-r3",17106058750,"04c631a6b4484eda2b5b7068aa6ea6be846647db2e9af26efe09d2378576e64b",50035377273) as z:
        old=z.read("BCM/BCMR3A0/Candidate.lean")
        diag=json.loads(z.read("BCM/BCMR3A0/full-source-evaluation.json"))["all_diagnostics"]
        req(diag and len(z.namelist())==30 and (d/"bcm-r3.zip").stat().st_size==523695 and H(old)=="5bf538c7a9c4bf2986b3a36f9065a2bfd84ba6e0324802e215482056739edd7e" and H(new)=="06b1fa07ec2608c1aa42964be670523df875884ab4455f397c6590ad50df22cf" and len(statements(old))==7 and statements(old)==statements(new),"R3 failure and statement equality")
        write("bcm-r3-repair.json",{"archive_sha256":H((d/"bcm-r3.zip").read_bytes()),"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag})
        new=old
    prior=api("/actions/runs/50034153805")
    req(prior["head_sha"]=="ce4e511d8986dd45781ad16559a1543d6640e8b6" and prior["conclusion"]=="failure","BCM R2 failure")
    with archive("bcm-r2",17106246859,"f74ff29385cc23e3b50a918cca65ea45be7c7d25af0f294cef756a097b727099",50034153805) as z:
        old=z.read("BCM/BCMR2A0/Candidate.lean")
        diag=json.loads(z.read("BCM/BCMR2A0/full-source-evaluation.json"))["all_diagnostics"]
        req(diag and len(z.namelist())==27 and (d/"bcm-r2.zip").stat().st_size==256369 and H(old)=="37685c82048a528f4d913d1b3cb2aa6655367ccda14d8193cb3b548aa4dd7046" and H(new)=="5bf538c7a9c4bf2986b3a36f9065a2bfd84ba6e0324802e215482056739edd7e" and len(statements(old))==7 and statements(old)==statements(new),"R2 failure and statement equality")
        write("bcm-r2-repair.json",{"archive_sha256":H((d/"bcm-r2.zip").read_bytes()),"statements_preserved":7,"old_blob":blob(old),"new_blob":blob(new),"diagnostics":diag})
        new=old
    req(blob(Path(candidate["path"]).read_bytes())==candidate["blob"],"candidate blob")
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":37,"nested_crc":3,"shared_nested_exact":2})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bcl-*.zip")})
    for path in d.glob("bcl-*.zip"): path.unlink()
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
    probe=d/"BCLBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bcl-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BCMSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bcm-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bcm-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bcm-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")
