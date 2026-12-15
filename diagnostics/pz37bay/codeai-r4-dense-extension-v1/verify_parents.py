#!/usr/bin/env python3
"""Bind actual BAX parent and exact canonical publication, then reobserve seven declarations."""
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
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bay-r1-exact-parent-gate"})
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
if sys.argv[1]=="history":
    req(pub["conclusion"]=="success" and pub["canonical"]==p["baseline_commit"],"unbound publication pack")
    run=api("/actions/runs/"+str(pub["publication_run"]))
    req(run["head_sha"]==p["baseline_commit"] and run["event"]=="push" and run["path"]==".github/workflows/pr-lean-fast-check.yml" and run["status"]=="completed" and run["conclusion"]=="success","exact publication not successful")
    jobs=api("/actions/runs/"+str(pub["publication_run"])+"/jobs?per_page=100")["jobs"]
    check=[j for j in jobs if j["id"]==pub["publication_job"] and j["name"]=="Changed Lean fast check" and j["conclusion"]=="success"]
    req(len(check)==1,"fallback canonical rebuild not successful")
    steps={s["name"]:s["conclusion"] for s in check[0]["steps"]}
    req(steps.get("Run changed Lean fast check")=="success" and steps.get("Save MGAP4D project olean cache from trusted branches")=="success","canonical cache not published")
    req(any(j["name"]=="Publish MCP CI completion receipt" and j["conclusion"]=="success" for j in jobs),"canonical completion receipt missing")
    failure=[j for j in jobs if j["id"]==pub["publication_relay_job"]]
    req(len(failure)==1 and any(s["name"]=="Verify delta and no-build imports without re-elaboration" and s["conclusion"]=="failure" for s in failure[0]["steps"]),"relay failure lineage")
    fail=cfg["r1_obstruction"]
    r1run=api("/actions/runs/"+str(fail["run"]))
    req(r1run["head_sha"]==fail["head"] and r1run["status"]=="completed" and r1run["conclusion"]=="failure","R1 obstruction run")
    r1jobs=api("/actions/runs/"+str(fail["run"])+"/jobs?per_page=100")["jobs"]
    r1job=[j for j in r1jobs if j["id"]==fail["job"] and j["conclusion"]=="failure"]
    req(len(r1job)==1,"R1 job failure")
    st={x["name"]:x["conclusion"] for x in r1job[0]["steps"]}
    req(st.get("Exact root, fixed candidate and source preflight")=="success" and st.get("Verify actual canonical publication and historical parent archives")=="failure" and st.get("Actual same-session Lean MCP full-source observation then direct Lean")=="skipped" and st.get("Preserve complete Sandbox success or obstruction evidence")=="success","R1 failure boundary")
    with archive("bay-r1-obstruction",fail["artifact"],fail["zip_sha256"],fail["run"]) as rz:
        req((d/"bay-r1-obstruction.zip").stat().st_size==fail["bytes"],"R1 ZIP bytes")
        req(set(rz.namelist())=={"fixed-head.txt","fixed-pack.json","formal-leaf.zip","independent-parent.zip","publication.zip","relay-obstruction.zip"},"R1 artifact coverage")
        oldraw=rz.read("fixed-pack.json"); old=json.loads(oldraw)
        req(H(oldraw)==fail["pack_sha256"] and hashlib.sha1(b"blob "+str(len(oldraw)).encode()+b"\0"+oldraw).hexdigest()==fail["pack_blob"] and rz.read("fixed-head.txt").decode().strip()==fail["head"],"R1 exact pack/head")
        req(old["baseline_commit"]==p["baseline_commit"] and old["groups"][0]["candidates"][0]["blob"]==cfg["r2_obstruction"]["candidate_blob"] and old["codeai_repair"]["parent"]==par,"R1 parent/candidate scope")
        original={n:rz.read(n) for n in rz.namelist() if n.endswith(".zip")}
        with zipfile.ZipFile(io.BytesIO(original["independent-parent.zip"])) as iz:
            oldir=json.loads(iz.read("independent-receipt.json"))
            req(type(oldir["run"]) is str and type(old["codeai_repair"]["parent"]["independent_run"]) is int and oldir["run"]==fail["receipt_value"] and old["codeai_repair"]["parent"]["independent_run"]==fail["pack_value"] and oldir["run"]!=old["codeai_repair"]["parent"]["independent_run"],"R1 mismatch replay")
            req(oldir["run"]==str(old["codeai_repair"]["parent"]["independent_run"]),"R2 exact typed identity")
    write("r1-obstruction-replay.json",{"head":fail["head"],"run":fail["run"],"artifact":fail["artifact"],"zip_sha256":fail["zip_sha256"],"old_comparison":False,"typed_comparison":True,"receipt_run":fail["receipt_value"],"pack_run":fail["pack_value"],"candidate_evaluated":False,"verified":True})
    with archive("relay-obstruction",16816866575,"8dc8bac1aab987bea4d935a45c4a3aa759367f7ffdad972d8cae9864761f2548",pub["publication_run"]) as z:
        req(z.namelist()==["verified-receipt.json"],"failed relay must not have publication receipt")
        raw=z.read("verified-receipt.json"); rr=json.loads(raw)
        req(H(raw)=="ff4aa1fdeef6d34ac5fc4bdbc93c9082f9a47f45d4460b80452df3cb9c31c806" and rr["merged_commit"]==p["baseline_commit"] and rr["audit"]==expected and rr["artifact_id"]==par["formal_leaf_artifact"],"relay failure receipt mismatch")
    with archive("publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        log=z.read("lean-fast.log")
        req(H(log)==pub["publication_log_sha256"] and clean(log.decode()) and b"Build completed successfully" in log and axioms(log.decode())==expected,"publication Lean log")
    with archive("formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and fr["head"]==par["formal_head"] and fr["test_merge"]==par["test_merge"] and fr["binding"]["tree"]==cfg["baseline_tree"] and fr["audit"]==expected,"formal leaf binding")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf member")
        req(rr["files"]==fr["files"],"relay/leaf member inventory differs")
    with archive("independent-parent",par["independent_artifact"],par["independent_zip_sha256"],par["independent_run"]) as z:
        raw=z.read("independent-receipt.json"); ir=json.loads(raw)
        req(H(raw)==par["independent_receipt_sha256"] and ir["independent_ci_success"] is True and ir["root"]==fr["base"] and type(ir["run"]) is str and type(par["independent_run"]) is int and par["independent_run"]>0 and re.fullmatch(r"[1-9][0-9]*",ir["run"]) is not None and ir["run"]==str(par["independent_run"]) and ir["runner"]=="GitHub Actions "+str(par["independent_runner"]) and ir["axioms"]==expected,"parent independent receipt")
        req(len(ir["files"])==39 and set(z.namelist())==set(ir["files"])|{"independent-receipt.json"},"parent receipt coverage")
        req(all(H(z.read(n))==v for n,v in ir["files"].items()),"parent member hashes")
        req(z.read("GREEN/BAX.lean")==parent.read_bytes() and H(parent.read_bytes())==par["source_sha256"],"parent exact source")
        nested=[n for n in z.namelist() if n.endswith(".zip")]
        req(len(nested)==6,"historical nested archive coverage")
        for n in nested:
            with zipfile.ZipFile(io.BytesIO(z.read(n))) as q: req(q.testzip() is None,"historical archive CRC "+n)
    req(all((d/n).read_bytes()==b for n,b in original.items()),"R1 nested archives differ from fresh downloads")
    # Load the independently fixed R3 archive before replaying the R2 -> R3 delta.
    r3=cfg["r3_obstruction"]
    def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
    r3run=api("/actions/runs/"+str(r3["run"]))
    req(r3run["head_sha"]==r3["head"] and r3run["status"]=="completed" and r3run["conclusion"]=="failure","R3 obstruction run")
    r3jobs=api("/actions/runs/"+str(r3["run"])+"/jobs?per_page=100")["jobs"]
    r3job=[j for j in r3jobs if j["id"]==r3["job"] and j["conclusion"]=="failure"]
    req(len(r3job)==1,"R3 job failure")
    rs3={x["name"]:x["conclusion"] for x in r3job[0]["steps"]}
    req(all(rs3.get(n)=="success" for n in ("Exact root, fixed candidate and source preflight","Verify actual canonical publication and historical parent archives","Reobserve parent seven axioms and explicitly build unchanged import targets","Preserve complete Sandbox success or obstruction evidence")) and rs3.get("Actual same-session Lean MCP full-source observation then direct Lean")=="failure","R3 failure boundary")
    with archive("bay-r3-obstruction",r3["artifact"],r3["zip_sha256"],r3["run"]) as q:
        req((d/"bay-r3-obstruction.zip").stat().st_size==r3["bytes"] and len(q.namelist())==r3["members"],"R3 ZIP coverage")
        pre="BAY/BAYR3A0/"
        fields={"fixed-pack.json":"pack_sha256","summary.json":"summary_sha256",pre+"receipt.json":"receipt_sha256",pre+"full-source-evaluation.json":"diagnostics_sha256",pre+"mcp-observation-1.json":"observation_sha256","bax-parent-reobservation.json":"parent_reobservation_sha256","canonical-dependency-prebuild.log":"prebuild_log_sha256","r2-obstruction-replay.json":"r2_replay_sha256","r1-obstruction-replay.json":"r1_replay_sha256"}
        req(all(H(q.read(n))==r3[k] for n,k in fields.items()),"R3 exact member hashes")
        r3packraw=q.read("fixed-pack.json"); r3pack=json.loads(r3packraw)
        r3source=q.read(pre+"Candidate.lean")
        req(blob(r3packraw)==r3["pack_blob"] and q.read("fixed-head.txt").decode().strip()==r3["head"],"R3 exact pack/head")
        req(blob(r3source)==r3["candidate_blob"] and H(r3source)==r3["candidate_sha256"] and r3pack["groups"][0]["candidates"][0]["blob"]==r3["candidate_blob"],"R3 exact source")
        req(r3pack["codeai_repair"]["r2_obstruction"]==cfg["r2_obstruction"],"R2/R3 historical metadata identity")
    # R2 failure is independent of the new candidate. Bind the archived source and exact repair.
    r2=cfg["r2_obstruction"]
    r2run=api("/actions/runs/"+str(r2["run"]))
    req(r2run["head_sha"]==r2["head"] and r2run["status"]=="completed" and r2run["conclusion"]=="failure","R2 obstruction run")
    r2jobs=api("/actions/runs/"+str(r2["run"])+"/jobs?per_page=100")["jobs"]
    r2job=[j for j in r2jobs if j["id"]==r2["job"] and j["conclusion"]=="failure"]
    req(len(r2job)==1,"R2 job failure")
    rs={x["name"]:x["conclusion"] for x in r2job[0]["steps"]}
    req(all(rs.get(n)=="success" for n in ("Exact root, fixed candidate and source preflight","Verify actual canonical publication and historical parent archives","Reobserve parent seven axioms and explicitly build unchanged import targets","Preserve complete Sandbox success or obstruction evidence")) and rs.get("Actual same-session Lean MCP full-source observation then direct Lean")=="failure","R2 failure boundary")
    with archive("bay-r2-obstruction",r2["artifact"],r2["zip_sha256"],r2["run"]) as rz:
        req((d/"bay-r2-obstruction.zip").stat().st_size==r2["bytes"] and len(rz.namelist())==r2["members"],"R2 ZIP coverage")
        prefix="BAY/BAYR2A0/"
        files={"fixed-pack.json":"pack_sha256","summary.json":"summary_sha256",prefix+"receipt.json":"receipt_sha256",prefix+"full-source-evaluation.json":"diagnostics_sha256",prefix+"mcp-observation-1.json":"observation_sha256","bax-parent-reobservation.json":"parent_reobservation_sha256","canonical-dependency-prebuild.log":"prebuild_log_sha256","r1-obstruction-replay.json":"r1_replay_sha256"}
        req(all(H(rz.read(n))==r2[k] for n,k in files.items()),"R2 exact member hashes")
        oldpackraw=rz.read("fixed-pack.json"); oldpack=json.loads(oldpackraw)
        oldsource=rz.read(prefix+"Candidate.lean")
        req(blob(oldpackraw)==r2["pack_blob"] and rz.read("fixed-head.txt").decode().strip()==r2["head"],"R2 exact pack/head")
        req(blob(oldsource)==r2["candidate_blob"] and H(oldsource)==r2["candidate_sha256"] and oldpack["groups"][0]["candidates"][0]["blob"]==r2["candidate_blob"],"R2 exact source")
        req(old["groups"][0]["candidates"][0]["blob"]==r2["candidate_blob"],"R1/R2 historical source identity")
        # All original pack fields except the candidate identity, explicit repair metadata, and status remain equal.
        import copy
        expectedpack=copy.deepcopy(oldpack)
        expectedpack["groups"][0]["candidates"]=r3pack["groups"][0]["candidates"]
        expectedpack["codeai_repair"]["scope"]=r3pack["codeai_repair"]["scope"]
        expectedpack["codeai_repair"]["r2_obstruction"]=r2
        expectedpack["preparation_status"]=r3pack["preparation_status"]
        req(expectedpack==r3pack and r3pack["groups"][0]["declarations"]==oldpack["groups"][0]["declarations"] and len(r3pack["groups"][0]["candidates"])==1,"R3 pack scope")
        oldline="    exact hcu.trans (h2.trans (by rw [h1,hu]))".encode()
        newline="    exact hcu.trans (h2.trans (by rw [RingHom.id_apply, h1, hu]))".encode()
        oldtype="(t : ℝ≥0)".encode(); newtype=b"(t : NNReal)"
        req(oldsource.count(oldline)==1 and oldsource.count(oldtype)==4,"R2 repair location count")
        patched=oldsource.replace(oldline,newline,1).replace(oldtype,newtype)
        before=oldsource.splitlines(); after=patched.splitlines()
        req(len(before)==len(after) and [i+1 for i,(a,b) in enumerate(zip(before,after)) if a!=b]==r2["changed_lines"]==[63,87,95,106,119],"R3 exact line delta")
        current=r3pack["groups"][0]["candidates"][0]
        actual=r3source
        req(actual==patched and blob(actual)==current["blob"]==r2["new_candidate_blob"] and H(actual)==r2["new_candidate_sha256"],"R3 repaired source exact bytes")
        summary=json.loads(rz.read("summary.json")); receipt=json.loads(rz.read(prefix+"receipt.json")); diag=json.loads(rz.read(prefix+"full-source-evaluation.json"))
        req(summary["head"]==r2["head"] and summary["baseline_commit"]==p["baseline_commit"] and summary["baseline_tree_preserved"] is True and summary["winners"]=={} and summary["mcp_client_starts"]==1 and summary["mcp_calls"]==2 and summary["records"]==[receipt],"R2 exact failure summary")
        req(receipt["blob"]==r2["candidate_blob"] and receipt["sha256"]==r2["candidate_sha256"] and receipt["status"]=="MCP_OBSTRUCTION" and receipt["failure_stage"]=="real_lean_mcp" and receipt["direct_called"] is False and receipt["mcp_gate"]=="HOLD" and receipt["full_source_evaluation"]==diag,"R2 receipt binding")
        req(diag["source_sha256"]==r2["candidate_sha256"] and diag["complete"] is True and diag["terminal"] is True and diag["accounted_declarations"]==8 and [x["name"] for x in diag["rows"]]==p["groups"][0]["declarations"],"R2 terminal declaration coverage")
        errors=diag["all_diagnostics"]
        req(len(errors)==9 and [x["line"] for x in errors]==r2["diagnostic_lines"] and all(x["severity"]=="error" for x in errors) and "RingHom.id" in errors[0]["message"] and all(("LE Type" if i%2==1 else "OfNat Type 0") in x["message"] for i,x in enumerate(errors) if i),"R2 exact diagnostic classes")
        req(diag["rows"][0]["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and diag["rows"][0]["axioms"]==par["expected_axioms"] and all(x["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in x["axioms"] for x in diag["rows"][1:]),"R2 exact obstruction inventory")
        nested=[n for n in rz.namelist() if n.endswith(".zip")]
        req(set(nested)=={"bay-r1-obstruction.zip","formal-leaf.zip","independent-parent.zip","publication.zip","relay-obstruction.zip"} and all(rz.read(n)==(d/n).read_bytes() for n in nested),"R2 historical archives equal fresh archives")
        for n in nested:
            with zipfile.ZipFile(io.BytesIO(rz.read(n))) as q: req(q.testzip() is None,"R2 nested CRC "+n)
    write("r2-obstruction-replay.json",{"verified":True,"head":r2["head"],"run":r2["run"],"artifact":r2["artifact"],"zip_sha256":r2["zip_sha256"],"r1_r2_source_blob":r2["candidate_blob"],"r3_source_blob":r2["new_candidate_blob"],"r3_source_sha256":r2["new_candidate_sha256"],"changed_lines":r2["changed_lines"],"terminal_declarations":8,"errors":9,"direct_called":False,"historical_nested_exact":5})
    # Replay R3's exact terminal obstruction, compare the entire R4 pack and source.
    with zipfile.ZipFile(d/"bay-r3-obstruction.zip") as q:
        summary=json.loads(q.read("summary.json")); receipt=json.loads(q.read(pre+"receipt.json")); diag=json.loads(q.read(pre+"full-source-evaluation.json"))
        req(summary["head"]==r3["head"] and summary["baseline_commit"]==p["baseline_commit"] and summary["baseline_tree_preserved"] is True and summary["winners"]=={} and summary["mcp_client_starts"]==1 and summary["mcp_calls"]==2 and summary["records"]==[receipt],"R3 exact failure summary")
        req(receipt["blob"]==r3["candidate_blob"] and receipt["sha256"]==r3["candidate_sha256"] and receipt["source_head"]==r3["head"] and receipt["status"]=="MCP_OBSTRUCTION" and receipt["failure_stage"]=="real_lean_mcp" and receipt["direct_called"] is False and receipt["mcp_gate"]=="HOLD" and receipt["full_source_evaluation"]==diag,"R3 receipt binding")
        req(diag["source_sha256"]==r3["candidate_sha256"] and diag["complete"] is True and diag["terminal"] is True and diag["accounted_declarations"]==8 and [x["name"] for x in diag["rows"]]==p["groups"][0]["declarations"],"R3 terminal declaration coverage")
        errors=diag["all_diagnostics"]
        req(len(errors)==1 and errors[0]["line"]==r3["diagnostic_line"]==130 and errors[0]["severity"]=="error" and all(s in errors[0]["message"] for s in ("Type mismatch","hF v","=ᶠ[ae")),"R3 exact ext obstruction")
        req(all(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and x["axioms"]==par["expected_axioms"] and not x["diagnostics"] for x in diag["rows"][:7]) and diag["rows"][7]["status"]=="AXIOM_OBSTRUCTION" and "sorryAx" in diag["rows"][7]["axioms"] and diag["rows"][7]["diagnostics"]==errors,"R3 exact obstruction inventory")
        req(json.loads(q.read("r2-obstruction-replay.json"))==json.loads((d/"r2-obstruction-replay.json").read_text()),"R3 archived R2 replay differs")
        req(json.loads(q.read("r1-obstruction-replay.json"))==json.loads((d/"r1-obstruction-replay.json").read_text()),"R3 archived R1 replay differs")
        nested=[n for n in q.namelist() if n.endswith(".zip")]
        req(set(nested)=={"bay-r1-obstruction.zip","bay-r2-obstruction.zip","formal-leaf.zip","independent-parent.zip","publication.zip","relay-obstruction.zip"} and all(q.read(n)==(d/n).read_bytes() for n in nested),"R3 historical archives equal fresh archives")
        for n in nested:
            with zipfile.ZipFile(io.BytesIO(q.read(n))) as x: req(x.testzip() is None,"R3 nested CRC "+n)
    expectedpack=copy.deepcopy(r3pack)
    expectedpack["groups"][0]["candidates"]=p["groups"][0]["candidates"]
    expectedpack["codeai_repair"]["scope"]=cfg["scope"]
    expectedpack["codeai_repair"]["r3_obstruction"]=r3
    expectedpack["preparation_status"]=p["preparation_status"]
    req(expectedpack==p and len(p["groups"][0]["candidates"])==1,"R4 exact pack scope")
    oldblock="  · ext v\n    exact hF v".encode()
    newblock="  · apply LinearMap.ext\n    intro v\n    exact hF v".encode()
    req(r3source.count(oldblock)==1 and r3source.splitlines()[128:130]==oldblock.splitlines() and r3["repair_line"]==129,"R4 exact repair location")
    patched=r3source.replace(oldblock,newblock,1)
    current=p["groups"][0]["candidates"][0]
    actual=Path(current["path"]).read_bytes()
    req(actual==patched and blob(actual)==current["blob"]==r3["new_candidate_blob"] and H(actual)==r3["new_candidate_sha256"],"R4 repaired source exact bytes")
    write("r3-obstruction-replay.json",{"verified":True,"head":r3["head"],"run":r3["run"],"artifact":r3["artifact"],"zip_sha256":r3["zip_sha256"],"r3_source_blob":r3["candidate_blob"],"r4_source_blob":r3["new_candidate_blob"],"r4_source_sha256":r3["new_candidate_sha256"],"repair_line":129,"terminal_declarations":8,"standard_axiom_rows":7,"errors":1,"direct_called":False,"historical_nested_exact":6})
    req(git("hash-object",str(parent))==par["source_blob"],"parent blob")
    write("publication-receipt.json",{"canonical":p["baseline_commit"],"run":pub["publication_run"],"job":pub["publication_job"],"artifact":pub["publication_artifact"],"zip_sha256":pub["publication_zip_sha256"],"log_sha256":pub["publication_log_sha256"],"fallback_rebuild":True,"cache_publication":True,"success":True})
    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"formal_leaf_files":8,"independent_files":39,"nested_archives":6,"relay_failure_preserved":True,"source_blob":par["source_blob"],"axioms":expected,"actual_archive_checked":True})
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
    probe=d/"BAXBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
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
    write("bax-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
else:
    raise RuntimeError("unknown stage")
