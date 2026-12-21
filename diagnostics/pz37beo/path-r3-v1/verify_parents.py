#!/usr/bin/env python3
"""Bind exact BEN publication, certified source, archived lineage, and reobserve 8 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"ben-exact-parent-gate"})
    with urllib.request.urlopen(q,timeout=120) as x: return json.load(x)
def archive(labeo,aid,digest,run):
    meta=api("/actions/artifacts/"+str(aid))
    req(not meta["expired"] and meta["digest"]=="sha256:"+digest and meta["workflow_run"]["id"]==run and meta["workflow_run"]["head_sha"]==api("/actions/runs/"+str(run))["head_sha"],"artifact origin "+labeo)
    path=d/(labeo+".zip")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","300","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(aid)+"/zip","-o",str(path)],check=True)
    raw=path.read_bytes()
    req(H(raw)==digest and len(raw)==meta["size_in_bytes"],"artifact bytes "+labeo)
    z=zipfile.ZipFile(io.BytesIO(raw))
    req(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"archive integrity "+labeo)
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
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Compare independent 8 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve complete Sandbox success or obstruction evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("ben-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"ben-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("ben-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"ben-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("ben-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"ben-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==35,"sandbox archive coverage")
        req(H(sz.read("GREEN/receipt.json"))=="b21514e02c2f2f4d4c68d4ee5f4a2eede211676582249f56583da5617e87dc50","parent sandbox receipt")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BEN.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))==set(),"parent nested")
        repair_names=['ben-r1-repair.json', 'ben-r2-repair.json']
        req(set(repair_names)=={n for n in sz.namelist() if n.endswith("-repair.json")},"all inherited and previous repair receipts")
        repairs={n:sz.read(n) for n in repair_names}
        inherited_pins={n:H(repairs[n]) for n in repairs if n.startswith('ben')}
        req(inherited_pins=={'ben-r1-repair.json': '16461e08f72c0154700e0c046f4858d82ff09da943b70712866fff6eead747c8', 'ben-r2-repair.json': '2f9eaace4c88aaa035399c4085c631649cc95cbc286e56ba380b9f7a5321ac79'} and H(sz.read("parent-history-receipt.json"))=="93402634f4261db79bf340dddaafebfeef7aa56f2c120c1b8acb3543819bf723","parent history")
        req(json.loads(sz.read("parent-history-receipt.json"))["canonical"]==par["prior_root"],"authenticated generation root")
        with archive("ben-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"ben-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==37 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BEN_R3_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==8,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BEN.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r3.zip")== (d/"ben-sandbox.zip").read_bytes(),"embended sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==1 and set(nested)=={"sandbox-r3.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            req(ir["root_tree"]=='633ba0ea21ba2a930efa2953326db1a4e8760921' and ir["publication_run"]==50703160909,"prior publication and tree")
            req(ir["shared_nested_exact"]==0 and ir["old_sandbox_member_count"]==35 and ir["old_sandbox_sha256"]==par["sandbox_zip_sha256"],"nested parent binding")
            req(all(iz.read(n)==b for n,b in repairs.items()),"repair cross-check")
            req(json.loads(iz.read("sandbox-r3-history.json"))["files"]=={n:H(sz.read(n)) for n in sz.namelist()},"sandbox 33 member hashes")
            for zz,rr,hh in ((sz,sr,par["sandbox_head"]),(iz,gr,par["independent_head"])):
                req(zz.read("fixed-head.txt").decode().strip()==rr["source_head"]==hh and json.loads(zz.read("fixed-pack.json"))["baseline_commit"]==par["prior_root"],"prior generation baseline")
                req(zz.read("BEN/BENR3A0/Candidate.lean")==parent.read_bytes() and rr["sha256"]==par["source_sha256"] and rr["blob"]==par["source_blob"],"exact prior candidate")
                req(rr["mcp_audit"]==rr["direct_audit"] and rr["mcp_gate"]==rr["direct_gate"]=="SUCCESS" and rr["mcp_called"] is True and rr["direct_called"] is True,"same-run declared gates")
                req(rr["mcp_audit"]["warning_count"]==rr["mcp_audit"]["error_count"]==0 and rr["mcp_audit"]["sorryAx"] is False,"clean audit")
                for key in ("full_source_evaluation","direct_full_source_evaluation"):
                    ev=rr[key]
                    req(ev["terminal"] is True and ev["complete"] is True and ev["expected_declarations"]==ev["accounted_declarations"]==8 and not ev["all_diagnostics"] and ev["source_sha256"]==par["source_sha256"] and {v["name"]:v["axioms"] for v in ev["rows"]}==expected,"prior full-source evaluation")
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r3.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    failures=[{'run': 50704980317, 'job': 156462314558, 'head': '08af552c6a4842afe8e1616d9a8c0ddb2d8655ad', 'conclusion': 'failure', 'artifact': 17397799110, 'bytes': 293882, 'zip_sha256': '36e3ba8ad97a8bf76f9fbff0f7f1301d4f156f6fb85835eeb088774e953b56ed', 'head_tree': 'dce1f086cf89b804588855ece8304dcfb91a39f7', 'members': 29}, {'run': 50706580134, 'job': 156467337770, 'head': 'de069f2afb7f12324aae1ead6641acd2fb16af38', 'conclusion': 'failure', 'artifact': 17399445486, 'bytes': 289603, 'zip_sha256': '7792fecbf2cb7de25dc8a45f48dcf76d7acb5e8cf6c7d93cedfd4f9b27d69434', 'head_tree': '9d95765957774ef9f8ef7aefa6186b9ab58bdf2c', 'members': 29}]
    for k,meta in enumerate(failures,1):
        job=api("/actions/jobs/"+str(meta["job"]))
        req(job["run_id"]==meta["run"] and job["conclusion"]=="failure" and api("/actions/runs/"+str(meta["run"]))["head_sha"]==meta["head"],"failed BEN job")
        with archive("ben-r"+str(k),meta["artifact"],meta["zip_sha256"],meta["run"]) as z:
            rep=json.loads(repairs["ben-r%d-repair.json"%k])
            req(rep["archive_sha256"]==meta["zip_sha256"] and rep["files"]=={n:H(z.read(n)) for n in z.namelist()} and z.read("fixed-head.txt").decode().strip()==meta["head"],"previous repair binding")
            req(rep["statements_preserved"]==8 and rep["wilson_statement_preserved"] and rep["notation_preserved_modulo_restrict_parentheses"] and rep["new_blob"]==par["source_blob"],"BEN repair chain")
    formal_log={'run': 50716573114, 'job': 156498978195, 'head': '5dec8aaa9c8ecb32fef75c73a75e38bbe4ab9c25', 'head_tree': '4e965e9153b4fc4ffb59ff4fae5028cc24773129', 'conclusion': 'success', 'artifact': 17402842912, 'bytes': 226221, 'zip_sha256': '87e085ba1de0143fd957f63992004275d3f26e56d7e21db9862fe53fefa3ceb4', 'lean_fast_log_sha256': 'b72441ee32d3bdf3bf167d95ced99d26dcb55c5f7079947e2ea33645c07f4211', 'axioms_verified': 8, 'members': 1}
    with archive("ben-formal-log",formal_log["artifact"],formal_log["zip_sha256"],formal_log["run"]) as z:
        log=z.read("lean-fast.log")
        req(formal_log["run"]==par["formal_run"] and H(log)==formal_log["lean_fast_log_sha256"] and axioms(log.decode())==expected and b"Build completed successfully" in log and b"Lean forbidden-token audit passed" in log,"prior full formal log")
    candidate=p["groups"][0]["candidates"][0]
    srcbytes=Path(candidate["path"]).read_bytes()
    req(re.findall(rb"(?m)^set_option quotPrecheck (.*)",srcbytes)==[b"false",b"true"]*42 and blob(srcbytes)==candidate["blob"],"exact source binding")
    previous=[{'run': 50719624686, 'job': 156508612599, 'head': 'f0da802a76c590cd7873f9278ba5d340222d8450', 'head_tree': '208031a62f7eea4ea49bee31f832a2e09a6ba03e', 'conclusion': 'failure', 'artifact': 17404481967, 'bytes': 304675, 'zip_sha256': 'cdb173930e6c1b73f7056ed794f3843566620813098867328c0df0e18d5e8d2e'}, {'run': 50721318321, 'job': 156514007107, 'head': '38d2ca7ae059c4cc2dbe34fdeae221a232abfbf2', 'head_tree': 'f6fb6f28fb9df42e50979fc43fc5138eeb206482', 'conclusion': 'failure', 'artifact': 17405196437, 'bytes': 276281, 'zip_sha256': '228b60d10629502a74d92a6fb3fca1c94d1ae5b6b8b2dcf2f5db42d9cb4fbbb5'}]
    for k,meta in enumerate(previous,1):
        job=api("/actions/jobs/"+str(meta["job"]))
        req(job["run_id"]==meta["run"] and job["conclusion"]=="failure" and api("/actions/runs/"+str(meta["run"]))["head_sha"]==meta["head"],"failed BEO job")
        label="beo-r"+str(k)
        with archive(label,meta["artifact"],meta["zip_sha256"],meta["run"]) as z:
            root=meta["head"]+":diagnostics/pz37beo/path-r%d-v1/"%k
            old=subprocess.check_output(["git","show",root+"candidate.lean.txt"])
            req(z.read("fixed-head.txt").decode().strip()==meta["head"] and z.read("fixed-pack.json")==subprocess.check_output(["git","show",root+"pack-r%d.json"%k]),"failure identity")
            n="BEO/BEOR%dA0/Candidate.lean"%k
            if n in z.namelist(): req(old==z.read(n),"candidate identity")
            req(len(statements(old))==8 and statements(old)==statements(srcbytes),"eight unchanged declaration headers")
            notation=lambda b: re.findall(rb"(?ms)^set_option quotPrecheck false.*?^set_option quotPrecheck true",b)
            req(notation(old.replace(b'local notation "SpaceEO(" M "," Q "," S "," v "," j "," R "," D "," A ")" =>\n  (\xe2\x88\x83 F : SpEO \xe2\x86\x92 (D \xe2\x86\x92\xe2\x82\x97[\xe2\x84\x9d] D), \xe2\x88\x83 U : SpEO \xe2\x86\x92 (R \xe2\x86\x92\xe2\x82\x97\xe1\xb5\xa2[\xe2\x84\x9d] R),\n    (\xe2\x88\x80 b x X, (F b x).val X = x.val (Tr b.val X)) \xe2\x88\xa7 (\xe2\x88\x80 b x, U b (j x) = j (F b x)) \xe2\x88\xa7\n    (\xe2\x88\x80 b x, U b (A x) = A (U b x)) \xe2\x88\xa7 (\xe2\x88\x80 b x, U (NegEO b) (U b x) = x) \xe2\x88\xa7\n    (\xe2\x88\x80 b c x, U b (U c x) = U (SumEO b c) x) \xe2\x88\xa7\n    (\xe2\x88\x80 x y : R, Tendsto (fun n => \xe2\x9f\xaaU (RayEO n) y,x\xe2\x9f\xab_\xe2\x84\x9d) atTop\n      (\xf0\x9d\x93\x9d (\xe2\x9f\xaav.val,x\xe2\x9f\xab_\xe2\x84\x9d * \xe2\x9f\xaav.val,y\xe2\x9f\xab_\xe2\x84\x9d))) \xe2\x88\xa7 ActionEO(M,Q,U))\n',b'local notation "SpaceEO(" M "," Q "," _S "," v "," j "," R "," D "," A ")" =>\n  (\xe2\x88\x83 F : SpEO \xe2\x86\x92 (D \xe2\x86\x92\xe2\x82\x97[\xe2\x84\x9d] D), \xe2\x88\x83 U : SpEO \xe2\x86\x92 (R \xe2\x86\x92\xe2\x82\x97\xe1\xb5\xa2[\xe2\x84\x9d] R),\n    (\xe2\x88\x80 b x X, (F b x).val X = x.val (Tr b.val X)) \xe2\x88\xa7 (\xe2\x88\x80 b x, U b (j x) = j (F b x)) \xe2\x88\xa7\n    (\xe2\x88\x80 b x, U b (A x) = A (U b x)) \xe2\x88\xa7 (\xe2\x88\x80 b x, U (NegEO b) (U b x) = x) \xe2\x88\xa7\n    (\xe2\x88\x80 b c x, U b (U c x) = U (SumEO b c) x) \xe2\x88\xa7\n    (\xe2\x88\x80 x y : R, Tendsto (fun n => \xe2\x9f\xaaU (RayEO n) y,x\xe2\x9f\xab_\xe2\x84\x9d) atTop\n      (\xf0\x9d\x93\x9d (\xe2\x9f\xaa(v).val,x\xe2\x9f\xab_\xe2\x84\x9d * \xe2\x9f\xaa(v).val,y\xe2\x9f\xab_\xe2\x84\x9d))) \xe2\x88\xa7 ActionEO(M,Q,U))\n') if k==1 else old)==notation(srcbytes),"unchanged local notation")
            write(label+"-repair.json",{"archive_sha256":meta["zip_sha256"],"old_blob":blob(old),"new_blob":blob(srcbytes),"statements_preserved":8,"notation_preserved_modulo_SpaceEO_projection_parentheses_and_unused_binder":True,"notation_byte_identical":notation(old)==notation(srcbytes),"diagnostic_repair":True,"wilson_statement_preserved":True,"files":{n:H(z.read(n)) for n in z.namelist()}})
        (d/(label+".zip")).unlink()
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":37,"nested_crc":1,"shared_nested_exact":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("ben-*.zip")})
    for path in d.glob("ben-*.zip"): path.unlink()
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
    probe=d/"BENBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("ben-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BEOSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"beo-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"beo-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("beo-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")


