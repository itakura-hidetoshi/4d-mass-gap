#!/usr/bin/env python3
"""Bind exact BED publication, certified source, archived lineage, and reobserve 9 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bed-exact-parent-gate"})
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
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Compare independent 9 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve complete Sandbox success or obstruction evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("bed-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bed-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bed-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bed-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bed-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bed-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==33,"sandbox archive coverage")
        req(H(sz.read("GREEN/receipt.json"))=="7b04d0f820a446bd87e8ff34ccd2bd3981f7b22dab38c05723baf5fdb4f0d050","parent sandbox receipt")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BED.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))==set(),"parent nested")
        repair_names=["bed-r1-repair.json"]
        req(set(repair_names)=={n for n in sz.namelist() if n.endswith("-repair.json")},"all inherited and previous repair receipts")
        repairs={n:sz.read(n) for n in repair_names}
        inherited_pins={n:H(repairs[n]) for n in repairs if n.startswith('bed')}
        req(inherited_pins=={'bed-r1-repair.json': 'f1eb3662d6ac32fda5b11ac87f35e5378b0df672a65cb262238f73f98258772d'} and H(sz.read("parent-history-receipt.json"))=="360ed1957096471e5dd80ba6c2aab38c7b71077ddd70f255d8158a3c4db65f28","previous history")
        req(json.loads(sz.read("parent-history-receipt.json"))["canonical"]==par["prior_root"],"authenticated generation root")
        with archive("bed-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bed-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==37 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BED_R2_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==9,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BED.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r2.zip")== (d/"bed-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==1 and set(nested)=={"sandbox-r2.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            req(ir["root_tree"]=='75e6242b5f025ed47c7de9e1823844b9809468ce' and ir["publication_run"]==50595650869,"prior publication and tree")
            req(ir["shared_nested_exact"]==0 and ir["old_sandbox_member_count"]==33 and ir["old_sandbox_sha256"]==par["sandbox_zip_sha256"],"nested parent binding")
            req(all(iz.read(n)==b for n,b in repairs.items()),"repair cross-check")
            req(json.loads(iz.read("sandbox-r2-history.json"))["files"]=={n:H(sz.read(n)) for n in sz.namelist()},"sandbox 33 member hashes")
            for zz,rr,hh in ((sz,sr,par["sandbox_head"]),(iz,gr,par["independent_head"])):
                req(zz.read("fixed-head.txt").decode().strip()==rr["source_head"]==hh and json.loads(zz.read("fixed-pack.json"))["baseline_commit"]==par["prior_root"],"prior generation baseline")
                req(zz.read("BED/BEDR2A0/Candidate.lean")==parent.read_bytes() and rr["sha256"]==par["source_sha256"] and rr["blob"]==par["source_blob"],"exact prior candidate")
                req(rr["mcp_audit"]==rr["direct_audit"] and rr["mcp_gate"]==rr["direct_gate"]=="SUCCESS" and rr["mcp_called"] is True and rr["direct_called"] is True,"same-run declared gates")
                req(rr["mcp_audit"]["warning_count"]==rr["mcp_audit"]["error_count"]==0 and rr["mcp_audit"]["sorryAx"] is False,"clean audit")
                for key in ("full_source_evaluation","direct_full_source_evaluation"):
                    ev=rr[key]
                    req(ev["terminal"] is True and ev["complete"] is True and ev["expected_declarations"]==ev["accounted_declarations"]==9 and not ev["all_diagnostics"] and ev["source_sha256"]==par["source_sha256"] and {v["name"]:v["axioms"] for v in ev["rows"]}==expected,"prior full-source evaluation")
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r2.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    fail={'run': 50597103342, 'job': 156123514776, 'head': 'ee0dad63284aacd315054e3e7d40f127717bcc26', 'head_tree': '8bcd28719c26802c767aede0619c15fe67c895be', 'artifact': 17354412158, 'bytes': 276503, 'zip_sha256': '3d1e6c4d9a349732ca69dd8f2f867094048c8ac4db88e61ca3eccee6256efc10', 'members': 29, 'conclusion': 'failure'}
    job=api("/actions/jobs/"+str(fail["job"]))
    req(job["run_id"]==fail["run"] and job["conclusion"]=="failure" and api("/actions/runs/"+str(fail["run"]))["head_sha"]==fail["head"],"BED R1 failure")
    with archive("bed-r1",fail["artifact"],fail["zip_sha256"],fail["run"]) as z:
        prev=json.loads(repairs["bed-r1-repair.json"])
        req((d/"bed-r1.zip").stat().st_size==fail["bytes"] and z.read("fixed-head.txt").decode().strip()==fail["head"] and len(z.namelist())==29,"failure origin and size")
        req(prev["files"]=={k:H(z.read(k)) for k in z.namelist()} and prev["archive_sha256"]==fail["zip_sha256"],"BED failure receipt")
        b=z.read("BED/BEDR1A0/Candidate.lean")
        req(blob(b)==prev["old_blob"] and prev["new_blob"]==par["source_blob"] and prev["statements_preserved"]==9 and prev["notation_preserved"] and statements(b)==statements(parent.read_bytes()),"BED repair")
        ev=json.loads(z.read("BED/BEDR1A0/full-source-evaluation.json"))
        req(ev["terminal"] and ev["complete"] and len(ev["all_diagnostics"])==2,"BED failed diagnostics")
    formal_log={'run': 50601275808, 'head': '07702779a66b59db2e5e3348f5b4ed515e37ef8a', 'artifact': 17355583419, 'bytes': 224792, 'zip_sha256': '7862d2d21e0421f7c5d814f441f7a1e11c1f3e418689b693e96b3fb8a0c2dec9', 'members': 1, 'lean_fast_log_sha256': '188a3504017f9c7cc3befadc07519f5f7f70a33b9a19c5350dfc7bd01f90b8b3', 'axioms_verified': 9}
    with archive("bed-formal-log",formal_log["artifact"],formal_log["zip_sha256"],formal_log["run"]) as zz:
        log=zz.read("lean-fast.log")
        req(formal_log["run"]==par["formal_run"] and (d/"bed-formal-log.zip").stat().st_size==formal_log["bytes"] and H(log)==formal_log["lean_fast_log_sha256"] and axioms(log.decode())==expected and b"Build completed successfully" in log and b"Lean forbidden-token audit passed" in log,"prior full formal log")
    candidate=p["groups"][0]["candidates"][0]
    srcbytes=Path(candidate["path"]).read_bytes()
    req(re.findall(rb"(?m)^set_option quotPrecheck (.*)",srcbytes)==[b"false",b"true"]*32 and blob(srcbytes)==candidate["blob"],"candidate binding")
    final=srcbytes
    srcbytes=subprocess.check_output(["git","show","56e7a1e192a6030432e2e099959a75383c18353e:diagnostics/pz37bee/path-r3-v1/candidate.lean.txt"])
    meta={'run': 50605087346, 'head': 'be081e453b914f16ea78bb66885b27a3c82228f1', 'head_tree': '31e2bfa4e95aa0368462bd02bc31203949b357a7', 'job': 156148505033, 'artifact': 17358506354, 'bytes': 277786, 'zip_sha256': '4243411dc68fead4751a735f7dcb400f37c04ab94612cd79d14727770da3eb8e', 'conclusion': 'failure'}
    job=api("/actions/jobs/"+str(meta["job"]))
    req(job["run_id"]==meta["run"] and job["conclusion"]=="failure" and api("/actions/runs/"+str(meta["run"]))["head_sha"]==meta["head"],"R1 provenance")
    with archive("bee-r1",meta["artifact"],meta["zip_sha256"],meta["run"]) as z:
        old=z.read("BEE/BEER1A0/Candidate.lean")
        req(old==subprocess.check_output(["git","show",meta["head"]+":diagnostics/pz37bee/path-r1-v1/candidate.lean.txt"]) and z.read("fixed-head.txt").decode().strip()==meta["head"],"old bytes")
        ev=json.loads(z.read("BEE/BEER1A0/full-source-evaluation.json"))
        req([x["line"] for x in ev["all_diagnostics"]]==[699,712,720] and ev["rows"][0]["status"]=="AXIOM_OBSERVED_STANDARD_ONLY","R1 diagnosis")
        repaired=old.replace(b'local notation "SiteEE"',b'set_option quotPrecheck false\nlocal notation "SiteEE"').replace(b'\ntheorem p4Q2PZ37BEE_transport',b'\nset_option quotPrecheck true\ntheorem p4Q2PZ37BEE_transport')
        req(repaired==srcbytes and len(statements(old))==3 and statements(old)==statements(srcbytes),"exact scoped quotation repair")
        write("bee-r1-repair.json",{"archive_sha256":meta["zip_sha256"],"old_blob":blob(old),"new_blob":blob(srcbytes),"statements_preserved":3,"notation_preserved":True,"wilson_statement_preserved":True,"files":{n:H(z.read(n)) for n in z.namelist()}})
    (d/"bee-r1.zip").unlink()
    meta={'run': 50607554346, 'head': '60ed765e2a8eedbd4454b67eede2e5620a7618f5', 'head_tree': 'cb5b16f964667b2241d850478ae86a1baa7d0ec6', 'job': 156156244852, 'artifact': 17358672517, 'bytes': 241442, 'zip_sha256': '0eaa1f4d8c9526ffeeb73e0e5860b690fa9a7e5419590828860141efdb18f9c1', 'conclusion': 'failure'}
    job=api("/actions/jobs/"+str(meta["job"]))
    req(job["run_id"]==meta["run"] and job["conclusion"]=="failure" and api("/actions/runs/"+str(meta["run"]))["head_sha"]==meta["head"],"R2 provenance")
    with archive("bee-r2",meta["artifact"],meta["zip_sha256"],meta["run"]) as z:
        root=meta["head"]+":diagnostics/pz37bee/path-r2-v1/"
        old=subprocess.check_output(["git","show",root+"candidate.lean.txt"])
        req(old==srcbytes and z.read("fixed-head.txt").decode().strip()==meta["head"] and z.read("fixed-pack.json")==subprocess.check_output(["git","show",root+"pack-r2.json"]),"R2 fixed candidate")
        req("summary.json" not in z.namelist() and z.read("bee-r1-repair.json")== (d/"bee-r1-repair.json").read_bytes(),"R2 pre-observation failure")
        write("bee-r2-repair.json",{"archive_sha256":meta["zip_sha256"],"old_blob":blob(old),"new_blob":blob(srcbytes),"statements_preserved":3,"notation_preserved":True,"wilson_statement_preserved":True,"files":{n:H(z.read(n)) for n in z.namelist()}})
    (d/"bee-r2.zip").unlink()
    meta={'run': 50608055079, 'head': '56e7a1e192a6030432e2e099959a75383c18353e', 'head_tree': 'fa6803616754ab502067b2dc85e473f6c0a39f54', 'job': 156157823651, 'artifact': 17360125127, 'bytes': 276286, 'zip_sha256': '42078c392d548321887b8f74ce41dd5110ecbd307257f69f5928a856a91d0eed', 'conclusion': 'failure'}
    job=api("/actions/jobs/"+str(meta["job"]))
    req(job["run_id"]==meta["run"] and job["conclusion"]=="failure" and api("/actions/runs/"+str(meta["run"]))["head_sha"]==meta["head"],"R3 provenance")
    with archive("bee-r3",meta["artifact"],meta["zip_sha256"],meta["run"]) as z:
        old=z.read("BEE/BEER3A0/Candidate.lean")
        req(old==srcbytes and z.read("fixed-head.txt").decode().strip()==meta["head"],"R3 candidate")
        rr=json.loads(z.read("BEE/BEER3A0/receipt.json"))
        req(rr["mcp_gate"]=="SUCCESS" and rr["direct_gate"]=="HOLD" and rr["direct_seconds"]>=420 and rr["exit_code"] is None,"direct incomplete")
        changed=old.decode().replace('local notation "ThermalEE" =>','local notation "ThermalBodyEE" =>').replace('set_option quotPrecheck false\nlocal notation "SiteEE"','def p4Q2PZ37BEE_thermal : ℝ → Measure Cfg → Prop := ThermalBodyEE\n\nlocal notation "ThermalEE" => p4Q2PZ37BEE_thermal\n\nset_option quotPrecheck false\nlocal notation "SiteEE"').replace('#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEE_transport','#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEE_thermal\n#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEE_transport')
        req(changed.encode()==final and statements(old)==statements(final),"definition extraction exact")
        write("bee-r3-repair.json",{"archive_sha256":meta["zip_sha256"],"old_blob":blob(old),"new_blob":blob(final),"statements_preserved":3,"thermal_body_exact":True,"wilson_statement_preserved":True,"files":{n:H(z.read(n)) for n in z.namelist()}})
    (d/"bee-r3.zip").unlink()
    meta={'run': 50610727487, 'head': 'add3a3dfcf92bd88de606f963a0dd513e7d37cf9', 'head_tree': 'd1be7a62310592f14b7c63ecd6ea1ff30644132b', 'job': 156166252941, 'artifact': 17358829890, 'bytes': 9344, 'zip_sha256': 'aa70f92fee6486f457d2b13d56697fbcdf892e0f8a0907cab6476d6209027a4c', 'conclusion': 'failure'}
    job=api("/actions/jobs/"+str(meta["job"]))
    req(job["run_id"]==meta["run"] and job["conclusion"]=="failure" and api("/actions/runs/"+str(meta["run"]))["head_sha"]==meta["head"],"R4 provenance")
    with archive("bee-r4",meta["artifact"],meta["zip_sha256"],meta["run"]) as z:
        root=meta["head"]+":diagnostics/pz37bee/path-r4-v1/"
        old=subprocess.check_output(["git","show",root+"candidate.lean.txt"])
        req(old==final and z.read("fixed-head.txt").decode().strip()==meta["head"] and z.read("fixed-pack.json")==subprocess.check_output(["git","show",root+"pack-r4.json"]),"R4 fixed candidate")
        write("bee-r4-repair.json",{"archive_sha256":meta["zip_sha256"],"old_blob":blob(old),"new_blob":blob(final),"statements_preserved":3,"notation_preserved":True,"wilson_statement_preserved":True,"files":{n:H(z.read(n)) for n in z.namelist()}})
    (d/"bee-r4.zip").unlink()
    srcbytes=final
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":37,"nested_crc":1,"shared_nested_exact":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bed-*.zip")})
    for path in d.glob("bed-*.zip"): path.unlink()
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
    probe=d/"BEDBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bed-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BEESupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bee-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bee-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bee-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")

