#!/usr/bin/env python3
"""Bind exact BDP publication, certified source, archived lineage, and reobserve 10 declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bdq-exact-parent-gate"})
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
    with archive("bdp-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"bdp-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("bdp-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"bdp-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    with archive("bdp-sandbox",par["sandbox_artifact"],par["sandbox_zip_sha256"],par["sandbox_run"]) as sz:
        req((d/"bdp-sandbox.zip").stat().st_size==par["sandbox_zip_bytes"] and len(sz.namelist())==34,"sandbox archive coverage")
        sr=json.loads(sz.read("GREEN/receipt.json"))
        req(sz.read("GREEN/BDP.lean")==parent.read_bytes() and sr["mcp_audit"]["axioms"]==expected and sr["direct_audit"]["axioms"]==expected and sr["gate_order"]==["real_lean_mcp","direct_lean","output"],"sandbox source and audits")
        statements=lambda b: re.findall(rb"(?ms)^theorem .*? := by",b)
        req(set(n for n in sz.namelist() if n.endswith(".zip"))==set(),"parent nested")
        repair_names=['bdo-r1-repair.json', 'bdp-r1-repair.json', 'bdp-r2-repair.json']
        req(set(repair_names)=={n for n in sz.namelist() if n.endswith("-repair.json")},"all inherited and previous repair receipts")
        repairs={n:sz.read(n) for n in repair_names}
        inherited_pins={'bdo-r1-repair.json': 'f74aab247186da76f1d94fda6e3113b0d426b1bf17b7011740531519ff9e657d'}
        req(all(H(repairs[n])==v for n,v in inherited_pins.items()),"inherited authenticated repairs")
        req(json.loads(sz.read("parent-history-receipt.json"))["canonical"]==par["prior_root"],"authenticated generation root")
        with archive("bdp-independent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as iz:
            raw=iz.read("independent-receipt.json"); ir=json.loads(raw)
            req(H(raw)==par["independent_receipt_sha256"] and (d/"bdp-independent.zip").stat().st_size==par["independent_zip_bytes"] and len(ir["files"])==38 and set(iz.namelist())=={"independent-receipt.json"}|set(ir["files"]),"independent receipt inventory")
            req(all(H(iz.read(n))==h for n,h in ir["files"].items()),"independent member hashes")
            req(ir["schema"]=="BDP_R3_INDEPENDENT_V1" and ir["independent_ci_success"] is True and ir["head"]==par["independent_head"] and ir["root"]==ir["prior_root"]==par["prior_root"] and type(ir["run"]) is str and ir["run"]==str(par["independent_run"]) and ir["job"]==par["independent_job"] and ir["runner_id"]==par["independent_runner"] and ir["prior_head"]==par["sandbox_head"] and ir["prior_run"]==par["sandbox_run"] and ir["prior_job"]==par["sandbox_job"] and ir["prior_runner_id"]==par["sandbox_runner"] and ir["candidate_bytes_match"] is True and ir["source_blob"]==par["source_blob"] and ir["source_sha256"]==par["source_sha256"] and ir["axioms"]==expected and ir["declarations"]==10,"independent exact lineage and audit")
            gr=json.loads(iz.read("GREEN/receipt.json"))
            req(iz.read("GREEN/BDP.lean")==parent.read_bytes() and gr["mcp_audit"]["axioms"]==expected and gr["direct_audit"]["axioms"]==expected and gr["gate_order"]==["real_lean_mcp","direct_lean","output"],"independent source and audits")
            req(iz.read("sandbox-r3.zip")== (d/"bdp-sandbox.zip").read_bytes(),"embedded sandbox exact bytes")
            nested=[n for n in iz.namelist() if n.endswith(".zip")]
            req(len(nested)==1 and set(nested)=={"sandbox-r3.zip"}|{n for n in sz.namelist() if n.endswith(".zip")},"nested inventory")
            req(ir["root_tree"]=='a43e06d06356f066164ccd62af9fcc3350f7d35b' and ir["publication_run"]==50466646629,"prior publication and tree")
            req(ir["shared_nested_exact"]==0 and ir["old_sandbox_member_count"]==34 and ir["old_sandbox_sha256"]==par["sandbox_zip_sha256"],"nested parent binding")
            req(all(iz.read(n)==b for n,b in repairs.items()),"repair cross-check")
            req(json.loads(iz.read("sandbox-r3-history.json"))["files"]=={n:H(sz.read(n)) for n in sz.namelist()},"sandbox 34 member hashes")
            for zz,rr,hh in ((sz,sr,par["sandbox_head"]),(iz,gr,par["independent_head"])):
                req(zz.read("fixed-head.txt").decode().strip()==rr["source_head"]==hh and json.loads(zz.read("fixed-pack.json"))["baseline_commit"]==par["prior_root"],"prior generation baseline")
                req(zz.read("BDP/BDPR3A0/Candidate.lean")==parent.read_bytes() and rr["sha256"]==par["source_sha256"] and rr["blob"]==par["source_blob"],"exact prior candidate")
                req(rr["mcp_audit"]==rr["direct_audit"] and rr["mcp_gate"]==rr["direct_gate"]=="SUCCESS" and rr["mcp_called"] is True and rr["direct_called"] is True,"same-run declared gates")
                req(rr["mcp_audit"]["warning_count"]==rr["mcp_audit"]["error_count"]==0 and rr["mcp_audit"]["sorryAx"] is False,"clean audit")
                for key in ("full_source_evaluation","direct_full_source_evaluation"):
                    ev=rr[key]
                    req(ev["terminal"] is True and ev["complete"] is True and ev["expected_declarations"]==ev["accounted_declarations"]==10 and not ev["all_diagnostics"] and ev["source_sha256"]==par["source_sha256"] and {v["name"]:v["axioms"] for v in ev["rows"]}==expected,"prior full-source evaluation")
            for n in nested:
                with zipfile.ZipFile(io.BytesIO(iz.read(n))) as nz: req(nz.testzip() is None,"nested CRC "+n)
                if n!="sandbox-r3.zip": req(iz.read(n)==sz.read(n),"shared nested ZIP "+n)
    candidate=p["groups"][0]["candidates"][0]
    req(blob(Path(candidate["path"]).read_bytes())==candidate["blob"],"candidate blob")
    for old in [{'head': '9900f8d32b683eb4d4d678d233e294f41bff0447', 'head_tree': 'e8cafd63f1a96d0b73b7f73949f5fb45919989fa', 'run': 50469361860, 'job': 155726621637, 'runner_id': 1000452681, 'artifact': 17303125213, 'bytes': 268719, 'zip_sha256': '12ded4eab48d2d966868ad7511fe17c3e8b55d24523282fefe2716edee67c5d8', 'conclusion': 'failure', 'members': 27, 'revision': 'r1', 'source_blob': 'be546e55a3c49bccf66986c6a2c931df64d60328'}]:
        label='bdp-'+old['revision']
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
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDP statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0].replace(b"(LinearMap.range I : Set _)",b"(Set.range I)")==current.split(b"\ntheorem ",1)[0] and b"have sameRange : Set.range I = (LinearMap.range I : Set H) := rfl" in current and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==9 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            if label=="bdp-r2":
                req(set(z.namelist())=={"fixed-head.txt","fixed-pack.json","bdo-r1.zip","bdo-publication.zip","bdo-formal-leaf.zip","bdo-independent.zip","bdo-sandbox.zip"},"R2 preflight")
                for n in z.namelist():
                    if n.endswith(".zip"):
                        req(H(z.read(n))=={'bdo-formal-leaf.zip': 'f10715d1d45dbdf15d2e1ae9877d91cfa3c8296717ef27a9b02446d6c2358754', 'bdo-independent.zip': '8e5f0f3331e9644c7bb9929423f470c47b7fe441f84a0f7e2b18e8afdfebf0b6', 'bdo-publication.zip': '690566e82103e070ace2e9db39820133f532e90e79a182406fc99647774a7099', 'bdo-r1.zip': 'cf550a894087bfab59bf002ced136063b8015ac8cb085566bc6d4f20fe3d95d9', 'bdo-sandbox.zip': 'e477cafae461fd2170682c5630e353ec268b605c49526fd55a272e51d1b83faa'}[n],"R2 parent ZIP "+n)
                        with zipfile.ZipFile(io.BytesIO(z.read(n))) as inner: req(inner.testzip() is None,"inner CRC")
            else:
                req(z.read("BDP/BDP"+old["revision"].upper()+"A0/Candidate.lean")==original,"exact failed Lean candidate")
            verified=({"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
            req(repairs[label+"-repair.json"]==(json.dumps(verified,indent=2,sort_keys=True)+"\n").encode(),"complete BDP repair receipt")
            if label=="bdp-r1": req(z.read("bdo-r1-repair.json")==repairs["bdo-r1-repair.json"],"prior repair chain")
            (d/(label+"-repair.json")).write_bytes(repairs[label+"-repair.json"])
    for old in [{'head': 'c03297099126e970be6439a94e0845dc0cc13223', 'head_tree': '004688dc5fb98f12abf7b2a0efe9c292a2f75816', 'run': 50470127055, 'job': 155729051338, 'runner_id': 1000452683, 'artifact': 17302906559, 'bytes': 9817138, 'zip_sha256': '954145dd457ab6103a160654146d5b692582a68bdc65f6d9c3087c0546787aec', 'conclusion': 'failure', 'members': 7, 'revision': 'r2', 'source_blob': '9649cf3635675f1408903944b81f7e1fa76ab0c3'}]:
        label='bdp-'+old['revision']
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
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDP statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0].replace(b"(LinearMap.range I : Set _)",b"(Set.range I)")==current.split(b"\ntheorem ",1)[0] and b"have sameRange : Set.range I = (LinearMap.range I : Set H) := rfl" in current and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==9 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            if label=="bdp-r2":
                req(set(z.namelist())=={"fixed-head.txt","fixed-pack.json","bdo-r1.zip","bdo-publication.zip","bdo-formal-leaf.zip","bdo-independent.zip","bdo-sandbox.zip"},"R2 preflight")
                for n in z.namelist():
                    if n.endswith(".zip"):
                        req(H(z.read(n))=={'bdo-formal-leaf.zip': 'f10715d1d45dbdf15d2e1ae9877d91cfa3c8296717ef27a9b02446d6c2358754', 'bdo-independent.zip': '8e5f0f3331e9644c7bb9929423f470c47b7fe441f84a0f7e2b18e8afdfebf0b6', 'bdo-publication.zip': '690566e82103e070ace2e9db39820133f532e90e79a182406fc99647774a7099', 'bdo-r1.zip': 'cf550a894087bfab59bf002ced136063b8015ac8cb085566bc6d4f20fe3d95d9', 'bdo-sandbox.zip': 'e477cafae461fd2170682c5630e353ec268b605c49526fd55a272e51d1b83faa'}[n],"R2 parent ZIP "+n)
                        with zipfile.ZipFile(io.BytesIO(z.read(n))) as inner: req(inner.testzip() is None,"inner CRC")
            else:
                req(z.read("BDP/BDP"+old["revision"].upper()+"A0/Candidate.lean")==original,"exact failed Lean candidate")
            verified=({"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
            req(repairs[label+"-repair.json"]==(json.dumps(verified,indent=2,sort_keys=True)+"\n").encode(),"complete BDP repair receipt")
            if label=="bdp-r1": req(z.read("bdo-r1-repair.json")==repairs["bdo-r1-repair.json"],"prior repair chain")
            (d/(label+"-repair.json")).write_bytes(repairs[label+"-repair.json"])
    for old in [{'head': '1c1996be315222235a53bac5f9f74ca9f288d24e', 'head_tree': 'ce4b8bc003d278a5133ddabb2b13d8ae77efcca6', 'run': 50475015171, 'job': 155744368481, 'runner_id': 1000452721, 'artifact': 17305060779, 'bytes': 246259, 'zip_sha256': '8e128c107a56824638c4af3981bf2149f8b5f16c82b2ddff054d2c80707e4e11', 'conclusion': 'failure', 'members': 22, 'revision': 'r1', 'source_blob': 'f5c24a78bf8e39f827b7b497e7cfe4a8ec0d0402'}]:
        label='bdq-'+old['revision']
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
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDQ statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0]==current.split(b"\ntheorem ",1)[0] and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==10 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            req(oldpack["groups"][0]["id"]=="BDP" and oc["id"]=="BDQR1A0" and {n:H(z.read(n)) for n in z.namelist()}=={'BDQSupport.lean': '077a542ad2fa59389da4e7ec7a9bfcca9f075f587c40c5b1b7ed5acb3f2541f5', 'BDPBeforePrebuild.lean': '8bf32eb0172c177ab1916d4ca86de19688b9076786fe42f8069f973485719b23', 'MCPImportProbe.lean': '89bf9eacba1e55b6204181743951b7b727c099df7143da7a8d8c427b7fcb472a', 'actual-mcp-exec-trace.log': 'd3e008b41cbe96225f125926ba4482f4fa6b0181414b43b04ba8a4b5dc422e47', 'actual-mcp-package-versions.json': 'f0b3c22d8e344fdfda26d0ffa0d4acc5af5e89222cb1417b8ec26bf039bfd254', 'actual-mcp-processes.json': 'b1c27572f32d56d1f58a4c0e77e0ca357200008769eeaf677da6b16ebcc6943d', 'bdp-parent-reobservation.json': 'd15d882e85948df4d99d48ffce63f297df094dcd9e77e595fe40e4478ec5f237', 'bdp-r1-repair.json': '195ceb271b29da916f5de5b9637d2e067c40f751a780a95768d9160ca835d6cf', 'bdp-r2-repair.json': '87e40eb479fd7b1c99ae1921b5f120d5357549bae9768eede49e761916ed4a7e', 'bdq-support-reobservation.json': '6f21083ea6ab73c6a80ee613f0a6b1a690733073ed9e7bef730d9df907752bf9', 'bdq-support.log': '55e2144711b7e9aace32ac9166933978e9fef8018eb5c41d7a16f33314882337', 'canonical-dependency-prebuild.json': 'c473f5ef6d39464aea60fe50470bbaa583c3b4e03365bae6a31a138d6f1d6671', 'canonical-dependency-prebuild.log': '28fe65dd61059e1a4ea8c3a2f1b9deecde37c15d5e1467d1346a5ebc9951da61', 'fixed-head.txt': '89f60bc2d66f6375de271eba4c3f1e6a32c573e2637e2ff66fadd5a45ca573e9', 'fixed-pack.json': 'cc325e46477cb42f93a7ef526ac61803cd9de7409d47225f653c0c473aced848', 'mcp-import-probe-1.json': '89c2ac174f87c34dcb6ba7d9a8a55d34e9ccd426913a25e29f4b5868e5b4df78', 'mcp-import-readiness.json': '6c91709e10fc7be5d7ab0fd962e09c3952b05cfeb815538d489f2406c8f1ce6c', 'parent-before-prebuild.log': '22e0540c24e0cb66ea5e9b239eb827531b63cc83c463a48f2337007c7dda8cf8', 'parent-after-prebuild.log': '22e0540c24e0cb66ea5e9b239eb827531b63cc83c463a48f2337007c7dda8cf8', 'parent-history-receipt.json': 'ef09ea6376fd1f3ee8410e678f663b1fa2bd4c76de7669d3bc96c628088e922e', 'publication-receipt.json': '994d6c57f949f941d2a8dd8c109c8c25586b2641d5738dfd77a20595f7b1766d', 'verified-archive-index.json': '7c8d779aecca3d415217e6ffe8df4b70f63a74add55d1ee30babbfc93addf01d'},"R1 exact pre-evaluation failure")
            write(label+"-repair.json",{"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
        (d/(label+".zip")).unlink()
    for old in [{'head': '8e6a642ab11140441553a89cc21d17ad2022f0b7', 'head_tree': 'a7b5629876e577280ca025d32f1e0b50e5cb8853', 'run': 50475570114, 'job': 155746093452, 'runner_id': 1000452722, 'artifact': 17305506868, 'bytes': 274222, 'zip_sha256': '6f334d0fc77cbcaab7f69963ac1b055a2f0daebe61ff18a3ff5ace292d18f328', 'conclusion': 'failure', 'members': 33, 'revision': 'r2', 'source_blob': 'f5c24a78bf8e39f827b7b497e7cfe4a8ec0d0402'}]:
        label='bdq-'+old['revision']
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
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDQ statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0]==current.split(b"\ntheorem ",1)[0] and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==10 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            req(z.read("BDQ/BDQ"+old["revision"].upper()+"A0/Candidate.lean")==original,"prior Lean bytes")
            write(label+"-repair.json",{"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
        (d/(label+".zip")).unlink()
    for old in [{'head': '157c1b8a661ebfc08e32dff371047be1a3ebc04e', 'head_tree': '49e17429b12c300fa43b0699aeafe9d7f1f8e83b', 'run': 50476852422, 'job': 155750081115, 'runner_id': 1000452725, 'artifact': 17306145962, 'bytes': 271081, 'zip_sha256': 'c4eac7292122f183df8d30d8b3b07993455904ebabdb602948d705964d5e4b3b', 'conclusion': 'failure', 'members': 32, 'revision': 'r3', 'source_blob': '5b1a712af00795206a37d05cb11499b894167d27'}]:
        label='bdq-'+old['revision']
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
            req(blob(original)==oc["blob"]==old["source_blob"] and statements(original)==statements(current) and len(statements(current))==10,"preserved BDQ statements "+label)
            def preamble(raw):
                return [n for n in raw.split(b"\ntheorem ",1)[0].splitlines() if not n.startswith(b"set_option quotPrecheck ")]
            req(original.split(b"\ntheorem ",1)[0]==current.split(b"\ntheorem ",1)[0] and [n for n in original.splitlines() if n.startswith(b"set_option")]==[n for n in current.splitlines() if n.startswith(b"set_option")] and current.count(b"set_option quotPrecheck false")==current.count(b"set_option quotPrecheck true")==10 and [n for n in original.splitlines() if n.startswith(b"local notation")]==[n for n in current.splitlines() if n.startswith(b"local notation")],"notation binding")
            req(all(z.read(n)==original for n in z.namelist() if n.endswith("/Candidate.lean")),"original candidate")
            req(z.read("BDQ/BDQ"+old["revision"].upper()+"A0/Candidate.lean")==original,"prior Lean bytes")
            write(label+"-repair.json",{"archive_sha256":old["zip_sha256"],"old_blob":oc["blob"],"new_blob":blob(current),"statements_preserved":10,"files":{n:H(z.read(n)) for n in z.namelist()},"failed_steps":[s["name"] for s in job["steps"] if s["conclusion"]=="failure"]})
        (d/(label+".zip")).unlink()
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"independent_members":38,"nested_crc":1,"shared_nested_exact":0})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("bdp-*.zip")})
    for path in d.glob("bdp-*.zip"): path.unlink()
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
    probe=d/"BDPBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bdp-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BDQSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"bdq-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"bdq-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("bdq-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")

