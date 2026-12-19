#!/usr/bin/env python3
"""Bind exact BDJ publication, certified source, archived lineage, and reobserve 14 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bdk-exact-parent-gate"})
    with urllib.request.urlopen(q,timeout=120) as x: return json.load(x)
def archive(label,aid,digest,run):
    meta=api("/actions/artifacts/"+str(aid))
    req(not meta["expired"] and meta["digest"]=="sha256:"+digest and meta["workflow_run"]["id"]==run and meta["workflow_run"]["head_sha"]==api("/actions/runs/"+str(run))["head_sha"],"artifact origin "+label)
    path=d/(label+".zip")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","300","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(aid)+"/zip","-o",str(path)],check=True)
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
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Compare independent 14 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve complete Sandbox success or obstruction evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("bdj-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bdj-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bdj-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bdj-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bdj-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bdj-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==36,"sandbox archive coverage")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BDJ.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))==set(),"parent nested")
        repair_names=['bdi-r1-repair.json', 'bdj-r1-repair.json', 'bdj-r2-repair.json', 'bdj-r3-repair.json', 'bdj-r4-repair.json']
        req(set(repair_names)=={n for n in sz.namelist() if n.endswith("-repair.json")},"all inherited and previous repair receipts")
        repairs={n:sz.read(n) for n in repair_names}
        inherited_pins={'bdi-r1-repair.json': '4ae66d9670cb318be821de25ac0bce84663177b089f787f23093babef150f977'}
        req(all(H(repairs[n])==v for n,v in inherited_pins.items()),"inherited authenticated repairs")
        req(json.loads(sz.read("parent-history-receipt.json"))["canonical"]==par["prior_root"],"authenticated generation root")
        with archive("bdj-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bdj-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==39 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BDJ_R5_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==14,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BDJ.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r5.zip")== (d/"bdj-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==1 and set(nested)=={"sandbox-r5.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            req(ir["root_tree"]=='4d1a97e0bfefe12bc69a1af54a5e8d87d4c3a53f' and ir["publication_run"]==50420772381,"prior publication and tree")
            req(ir["shared_nested_exact"]==0 and ir["old_sandbox_member_count"]==36 and ir["old_sandbox_sha256"]==par["sandbox_zip_sha256"],"nested parent binding")
            req(all(iz.read(n)==b for n,b in repairs.items()),"repair cross-check")
            req(json.loads(iz.read("sandbox-r5-history.json"))["files"]=={n:H(sz.read(n)) for n in sz.namelist()},"sandbox 36 member hashes")
            for zz,rr,hh in ((sz,sr,par["sandbox_head"]),(iz,gr,par["independent_head"])):
                req(zz.read("fixed-head.txt").decode().strip()==rr["source_head"]==hh and json.loads(zz.read("fixed-pack.json"))["baseline_commit"]==par["prior_root"],"prior generation baseline")
                req(zz.read("BDJ/BDJR5A0/Candidate.lean")==parent.read_bytes() and rr["sha256"]==par["source_sha256"] and rr["blob"]==par["source_blob"],"exact prior candidate")
                req(rr["mcp_audit"]==rr["direct_audit"] and rr["mcp_gate"]==rr["direct_gate"]=="SUCCESS" and rr["mcp_called"] is True and rr["direct_called"] is True,"same-run declared gates")
                req(rr["mcp_audit"]["warning_count"]==rr["mcp_audit"]["error_count"]==0 and rr["mcp_audit"]["sorryAx"] is False,"clean audit")
                for key in ("full_source_evaluation","direct_full_source_evaluation"):
                    ev=rr[key]
                    req(ev["terminal"] is True and ev["complete"] is True and ev["expected_declarations"]==ev["accounted_declarations"]==14 and not ev["all_diagnostics"] and ev["source_sha256"]==par["source_sha256"] and {v["name"]:v["axioms"] for v in ev["rows"]}==expected,"prior full-source evaluation")
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r5.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    candidate=p["groups"][0]["candidates"][0]
    req(blob(Path(candidate["path"]).read_bytes())==candidate["blob"],"candidate blob")
    inherited=['bdi-r1-repair.json']
    failures=[{'head': '61bf8415c7a75e9da823f61e350da5065e62c45b', 'head_tree': '59def623da6ae292829fdbde10410215fc662f30', 'run': 50422428260, 'job': 155575735365, 'artifact': 17283800578, 'bytes': 440496, 'zip_sha256': '2baec418cd5912bf616e2f914d421e4873e5b3a6885d225b8e8f1b00e6a9e9b1', 'runner_id': 1000452400, 'members': 34}, {'head': 'b7adc02e216bb17d4d0ecea33b628724517456cd', 'head_tree': '2ee3ba360c04d5c4f4bb1a135e763e0eb1ec4bb1', 'run': 50424850473, 'job': 155583772457, 'artifact': 17285441642, 'bytes': 335133, 'zip_sha256': '873bb59c470647487c290a3692cd9dfd7f4226410e0da1529a3839a0cf89e242', 'runner_id': 1000452420, 'members': 43}, {'head': '77c8600fae4f1df41b9f8ac12199ab2556d76d99', 'head_tree': 'c5ab667d112fa992427f24a04cfa530baf2770f0', 'run': 50428897734, 'job': 155597145315, 'artifact': 17286128309, 'bytes': 274931, 'zip_sha256': '86bc2e2b4a63bb112df7bcb5e768a17ddff00af94fcd52b727d9150b650fb109', 'runner_id': 1000452431, 'members': 44}, {'head': 'd76cc5829265b2bb90393775103deebd9e4eaeb2', 'head_tree': 'c6c4b15b73cf8fc6342c06287dd41360e5d1f6af', 'run': 50433011060, 'job': 155610856096, 'artifact': 17289065089, 'bytes': 277499, 'zip_sha256': '085d7425b95fc6b5f521f12bf6e36b2adfdf6a956dd0b7f7975fecb42d9a8497', 'runner_id': 1000452456, 'members': 45}]
    for attempt,old in enumerate(failures,1):
        label=f"bdj-r{attempt}"
        prior=api("/actions/runs/"+str(old["run"]))
        job=api("/actions/jobs/"+str(old["job"]))
        req(prior["head_sha"]==old["head"] and prior["event"]=="pull_request" and prior["conclusion"]=="failure" and job["run_id"]==old["run"] and job["conclusion"]=="failure" and job["runner_id"]==old["runner_id"],"prior failure binding "+label)
        with archive(label,old["artifact"],old["zip_sha256"],old["run"]) as z:
            oldpack=json.loads(z.read("fixed-pack.json"))
            oc=oldpack["groups"][0]["candidates"][0]
            req(oldpack["baseline_commit"]==par["prior_root"] and z.read("fixed-head.txt").decode().strip()==prior["head_sha"] and (d/(label+".zip")).stat().st_size==old["bytes"],"failed generation root "+label)
            import base64
            original=base64.b64decode(api("/git/blobs/"+oc["blob"])["content"])
            current=parent.read_bytes()
            req(blob(original)==oc["blob"] and statements(original)==statements(current) and len(statements(current))==14,"preserved theorem statements "+label)
            def prelude(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if n.strip() and not n.startswith(b"set_option quotPrecheck ")]
            req(prelude(original)==prelude(current),"unchanged imports and local notation bodies "+label)
            for prior_attempt in range(1,attempt):
                intermediate_name=f"bdj-r{prior_attempt}-repair.json"
                intermediate=json.loads(z.read(intermediate_name))
                req(intermediate=={**json.loads(repairs[intermediate_name]),"new_blob":oc["blob"]},"intermediate repair chain "+label)
            req(len(z.namelist())==old["members"] and z.read(f"BDJ/BDJR{attempt}A0/Candidate.lean")==original,"original source and inventory "+label)
            req(all(z.read(n)==repairs[n] for n in inherited),"inherited historical repair "+label)
            receipt=label+"-repair.json"
            verified={"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":14,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]}
            req(repairs[receipt]==(json.dumps(verified,indent=2,sort_keys=True)+"\n").encode(),"all repair member digests and lineage "+label)
            (d/receipt).write_bytes(repairs[receipt])

    for old in [{'head': '5c7529238f387774dd57533fac74d3b86a3273a6', 'head_tree': '418cfd8208f4e3c99257824a476a0a9f082465e0', 'run': 50443017463, 'job': 155643535408, 'runner_id': 1000452517, 'artifact': 17291532298, 'bytes': 273764, 'zip_sha256': '1cf57b36a6a7a2bc51384033c0a4f6c81a6efb45018a2982fe3f477f383d5c15', 'conclusion': 'failure', 'members': 30, 'source_blob': '9a9df7d38652140afd2e543af6fe522c3d7387ad', 'revision': 'r1'}, {'head': '8e45659f1fffc2e27ae567449619e0895c6d9c70', 'head_tree': '05c1aac3b2b99c4f6f02b6b7c8d343b16bb1e21e', 'run': 50443746662, 'job': 155645876118, 'runner_id': 1000452522, 'artifact': 17291987515, 'bytes': 269307, 'zip_sha256': '96359184d531dcb5f6b7720ed62ca9c3859f91b8dec16942d50da0d8400f214b', 'conclusion': 'failure', 'members': 31, 'source_blob': 'db56271bc2735b86e3cea95427958f5d86a28f46', 'revision': 'r2'}]:
        label='bdk-'+old['revision']
        prior=api("/actions/runs/"+str(old["run"]))
        job=api("/actions/jobs/"+str(old["job"]))
        req(prior["head_sha"]==old["head"] and prior["event"]=="pull_request" and prior["conclusion"]=="failure" and job["run_id"]==old["run"] and job["conclusion"]=="failure" and job["runner_id"]==old["runner_id"],"failure binding "+label)
        with archive(label,old["artifact"],old["zip_sha256"],old["run"]) as z:
            oldpack=json.loads(z.read("fixed-pack.json"))
            oc=oldpack["groups"][0]["candidates"][0]
            req(oldpack["baseline_commit"]==p["baseline_commit"] and z.read("fixed-head.txt").decode().strip()==old["head"] and (d/(label+".zip")).stat().st_size==old["bytes"] and len(z.namelist())==old["members"],"failed root "+label)
            import base64
            original=base64.b64decode(api("/git/blobs/"+oc["blob"])["content"])
            current=Path(candidate["path"]).read_bytes()
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==9,"preserved BDK statements "+label)
            req(original.split(b"\ntheorem ",1)[0]==current.split(b"\ntheorem ",1)[0] and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            write(label+"-repair.json",{"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":9,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
        (d/(label+".zip")).unlink()
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":39,"nested_crc":1,"shared_nested_exact":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bdj-*.zip")})
    for path in d.glob("bdj-*.zip"): path.unlink()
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
    probe=d/"BDJBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bdj-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BDKSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bdk-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bdk-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bdk-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")

