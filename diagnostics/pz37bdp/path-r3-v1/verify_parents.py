#!/usr/bin/env python3
"""Bind exact BDO publication, certified source, archived lineage, and reobserve 10 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bdp-exact-parent-gate"})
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
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Compare independent 10 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve complete Sandbox success or obstruction evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("bdo-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bdo-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bdo-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bdo-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bdo-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bdo-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==33,"sandbox archive coverage")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BDO.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))==set(),"parent nested")
        repair_names=['bdn-r1-repair.json', 'bdn-r2-repair.json', 'bdo-r1-repair.json']
        req(set(repair_names)=={n for n in sz.namelist() if n.endswith("-repair.json")},"all inherited and previous repair receipts")
        repairs={n:sz.read(n) for n in repair_names}
        inherited_pins={'bdn-r1-repair.json': 'ab3f540b981dc3608a345504cfa21f2dc6d2ff966c4251a44a6154ad2b448813', 'bdn-r2-repair.json': 'b258e5e9e4dd9706c6f907d48e634bbf3dd37ea3ed5c03e8a0ede1ed58848fa6'}
        req(all(H(repairs[n])==v for n,v in inherited_pins.items()),"inherited authenticated repairs")
        req(json.loads(sz.read("parent-history-receipt.json"))["canonical"]==par["prior_root"],"authenticated generation root")
        with archive("bdo-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bdo-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==36 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BDO_R2_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==10,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BDO.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r2.zip")== (d/"bdo-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==1 and set(nested)=={"sandbox-r2.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            req(ir["root_tree"]=='40e12b70fc66307d3c917043d42191b38b09545d' and ir["publication_run"]==50459981153,"prior publication and tree")
            req(ir["shared_nested_exact"]==0 and ir["old_sandbox_member_count"]==33 and ir["old_sandbox_sha256"]==par["sandbox_zip_sha256"],"nested parent binding")
            req(all(iz.read(n)==b for n,b in repairs.items()),"repair cross-check")
            req(json.loads(iz.read("sandbox-r2-history.json"))["files"]=={n:H(sz.read(n)) for n in sz.namelist()},"sandbox 33 member hashes")
            for zz,rr,hh in ((sz,sr,par["sandbox_head"]),(iz,gr,par["independent_head"])):
                req(zz.read("fixed-head.txt").decode().strip()==rr["source_head"]==hh and json.loads(zz.read("fixed-pack.json"))["baseline_commit"]==par["prior_root"],"prior generation baseline")
                req(zz.read("BDO/BDOR2A0/Candidate.lean")==parent.read_bytes() and rr["sha256"]==par["source_sha256"] and rr["blob"]==par["source_blob"],"exact prior candidate")
                req(rr["mcp_audit"]==rr["direct_audit"] and rr["mcp_gate"]==rr["direct_gate"]=="SUCCESS" and rr["mcp_called"] is True and rr["direct_called"] is True,"same-run declared gates")
                req(rr["mcp_audit"]["warning_count"]==rr["mcp_audit"]["error_count"]==0 and rr["mcp_audit"]["sorryAx"] is False,"clean audit")
                for key in ("full_source_evaluation","direct_full_source_evaluation"):
                    ev=rr[key]
                    req(ev["terminal"] is True and ev["complete"] is True and ev["expected_declarations"]==ev["accounted_declarations"]==10 and not ev["all_diagnostics"] and ev["source_sha256"]==par["source_sha256"] and {v["name"]:v["axioms"] for v in ev["rows"]}==expected,"prior full-source evaluation")
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r2.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    candidate=p["groups"][0]["candidates"][0]
    req(blob(Path(candidate["path"]).read_bytes())==candidate["blob"],"candidate blob")
    for old in [{'head': '7bd8b7bb72f9a403acf926165677d726cf961355', 'head_tree': 'c643dd404ffaabb538d25c0d38ccaa14ec7cf6f3', 'run': 50463412640, 'job': 155707935195, 'runner_id': 1000452645, 'artifact': 17299553683, 'bytes': 269998, 'zip_sha256': 'cf550a894087bfab59bf002ced136063b8015ac8cb085566bc6d4f20fe3d95d9', 'conclusion': 'failure', 'members': 29, 'source_blob': '191a430ba61f38af6f1a030c315f0b645ed9985e', 'revision': 'r1'}]:
        label='bdo-'+old['revision']
        prior=api("/actions/runs/"+str(old["run"]))
        job=api("/actions/jobs/"+str(old["job"]))
        req(prior["head_sha"]==old["head"] and prior["event"]=="pull_request" and prior["conclusion"]=="failure" and job["run_id"]==old["run"] and job["conclusion"]=="failure" and job["runner_id"]==old["runner_id"],"failure binding "+label)
        with archive(label,old["artifact"],old["zip_sha256"],old["run"]) as z:
            oldpack=json.loads(z.read("fixed-pack.json"))
            oc=oldpack["groups"][0]["candidates"][0]
            req(oldpack["baseline_commit"]==par["prior_root"] and z.read("fixed-head.txt").decode().strip()==old["head"] and (d/(label+".zip")).stat().st_size==old["bytes"] and len(z.namelist())==old["members"],"failed root "+label)
            import base64
            original=base64.b64decode(api("/git/blobs/"+oc["blob"])["content"])
            current=parent.read_bytes()
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDO statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0]==current.split(b"\ntheorem ",1)[0] and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==8 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            verified=({"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
            req(repairs[label+"-repair.json"]==(json.dumps(verified,indent=2,sort_keys=True)+"\n").encode(),"R1 complete repair receipt")
            req(all(z.read(n)==repairs[n] for n in inherited_pins),"inherited repair receipts")
            (d/(label+"-repair.json")).write_bytes(repairs[label+"-repair.json"])
    for old in [{'head': '9900f8d32b683eb4d4d678d233e294f41bff0447', 'head_tree': 'e8cafd63f1a96d0b73b7f73949f5fb45919989fa', 'run': 50469361860, 'job': 155726621637, 'runner_id': 1000452681, 'artifact': 17303125213, 'bytes': 268719, 'zip_sha256': '12ded4eab48d2d966868ad7511fe17c3e8b55d24523282fefe2716edee67c5d8', 'conclusion': 'failure', 'members': 27, 'revision': 'r1', 'source_blob': 'be546e55a3c49bccf66986c6a2c931df64d60328'}]:
        label='bdp-'+old['revision']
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
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDP statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0].replace(b"(LinearMap.range I : Set _)",b"(Set.range I)")==current.split(b"\ntheorem ",1)[0] and b"have sameRange : Set.range I = (LinearMap.range I : Set H) := rfl" in current and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==9 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            if label=="bdp-r2":
                req(set(z.namelist())=={"fixed-head.txt","fixed-pack.json","bdo-r1.zip","bdo-publication.zip","bdo-formal-leaf.zip","bdo-independent.zip","bdo-sandbox.zip"},"R2 preflight")
                for n in z.namelist():
                    if n.endswith(".zip"):
                        req(z.read(n)==(d/n).read_bytes(),"R2 parent ZIP "+n)
                        with zipfile.ZipFile(io.BytesIO(z.read(n))) as inner: req(inner.testzip() is None,"inner CRC")
            else:
                req(z.read("BDP/BDP"+old["revision"].upper()+"A0/Candidate.lean")==original,"exact failed Lean candidate")
            write(label+"-repair.json",{"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
        (d/(label+".zip")).unlink()
    for old in [{'head': 'c03297099126e970be6439a94e0845dc0cc13223', 'head_tree': '004688dc5fb98f12abf7b2a0efe9c292a2f75816', 'run': 50470127055, 'job': 155729051338, 'runner_id': 1000452683, 'artifact': 17302906559, 'bytes': 9817138, 'zip_sha256': '954145dd457ab6103a160654146d5b692582a68bdc65f6d9c3087c0546787aec', 'conclusion': 'failure', 'members': 7, 'revision': 'r2', 'source_blob': '9649cf3635675f1408903944b81f7e1fa76ab0c3'}]:
        label='bdp-'+old['revision']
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
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDP statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0].replace(b"(LinearMap.range I : Set _)",b"(Set.range I)")==current.split(b"\ntheorem ",1)[0] and b"have sameRange : Set.range I = (LinearMap.range I : Set H) := rfl" in current and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==9 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            if label=="bdp-r2":
                req(set(z.namelist())=={"fixed-head.txt","fixed-pack.json","bdo-r1.zip","bdo-publication.zip","bdo-formal-leaf.zip","bdo-independent.zip","bdo-sandbox.zip"},"R2 preflight")
                for n in z.namelist():
                    if n.endswith(".zip"):
                        req(z.read(n)==(d/n).read_bytes(),"R2 parent ZIP "+n)
                        with zipfile.ZipFile(io.BytesIO(z.read(n))) as inner: req(inner.testzip() is None,"inner CRC")
            else:
                req(z.read("BDP/BDP"+old["revision"].upper()+"A0/Candidate.lean")==original,"exact failed Lean candidate")
            write(label+"-repair.json",{"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
        (d/(label+".zip")).unlink()
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":36,"nested_crc":1,"shared_nested_exact":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bdo-*.zip")})
    for path in d.glob("bdo-*.zip"): path.unlink()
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
    probe=d/"BDOBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bdo-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BDPSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bdp-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bdp-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bdp-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")

