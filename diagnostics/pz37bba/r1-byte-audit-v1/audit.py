#!/usr/bin/env python3
"""Actual archived BBA R1 byte audit; no fresh Lean evaluation or promotion."""
import hashlib, json, os, pathlib, shutil, subprocess, sys, urllib.request, zipfile
from pathlib import Path
ROOT="3f2db565a48ad3faeed7dc6ca5e0ea301acb495a"
TREE="5bc2e1bde1fdd4b3c0b55dd33a5e4b897f2bbf5c"
MATH="0b36c25303fa67c7dceffc63588fa350fb40a7fb"
OLD="f84be7f48a6a6c0ec3d6012460077db9926f5cd2"
NEW="5cf3608f8318f6ab8a0c0f7a1486c534d0b1838a"
NEW_TREE="d47365f924de21b7e3260eaefd46b37d674a32a9"
SOURCE="diagnostics/pz37bba/strong-continuity-r1-v1/candidate.lean.txt"
PACK="diagnostics/pz37bba/strong-continuity-r1-v1/pack-r1.json"
FIX="diagnostics/pz37bba/r1-independent-v1/fixed-sandbox.json"
OLD_RUN,OLD_JOB,OLD_ART=49477920534,152313954668,16850565832
NEW_RUN,NEW_JOB,NEW_ART=49480600232,152322849811,16851044358
NEW_SHA="bbf19544a30073f1de9318c991770a7eae20f06b963fb1d9ffe288becd41d8e8"
NEW_BYTES=546430438
PARENT=["baz-formal-leaf.zip","baz-independent.zip","baz-publication.zip","baz-sandbox.zip"]
STD=["Classical.choice","Quot.sound","propext"]
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def git(*args): return subprocess.check_output(["git",*args])
def gt(*args): return git(*args).decode().strip()
def H(raw): return hashlib.sha256(raw).hexdigest()
def streamhash(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1024*1024),b""): h.update(b)
    return h.hexdigest()
def hashfile(p):
    with p.open("rb") as f: return streamhash(f)
def hashmember(z,n):
    with z.open(n) as f: return streamhash(f)
def same(a,b):
    while True:
        x,y=a.read(1024*1024),b.read(1024*1024)
        if x!=y: return False
        if not x: return True
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def api(path):
    q=urllib.request.Request(os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bba-byte-audit"})
    with urllib.request.urlopen(q,timeout=120) as r: return json.load(r)
def job(run,jid,head,mandatory):
    r=api("/actions/runs/"+str(run))
    req(r["head_sha"]==head and r["event"]=="pull_request" and r["status"]=="completed" and r["conclusion"]=="success","exact run")
    j=api("/actions/jobs/"+str(jid))
    req(j["run_id"]==run and j["conclusion"]=="success" and type(j["runner_id"]) is int and j["runner_id"]>0 and j["runner_name"],"exact job")
    st={s["name"]:s["conclusion"] for s in j["steps"]}
    req(all(st.get(n)=="success" for n in mandatory),"mandatory steps")
    return j
def download(p,aid,run,head,digest,size):
    m=api("/actions/artifacts/"+str(aid))
    req(not m["expired"] and m["workflow_run"]["id"]==run and m["workflow_run"]["head_sha"]==head and m["digest"]=="sha256:"+digest and m["size_in_bytes"]==size,"artifact metadata binding")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","600","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(aid)+"/zip","-o",str(p)],check=True)
    req(p.stat().st_size==size and hashfile(p)==digest,"downloaded bytes")
def crc(z,scope):
    names=z.namelist()
    req(len(names)==len(set(names)) and all(not n.endswith("/") for n in names) and z.testzip() is None,"CRC/inventory "+scope)
    return len(names)
def record(z,head,c,decl,expect):
    raw=z.read("GREEN/receipt.json"); g=json.loads(raw)
    s=json.loads(z.read("summary.json")); b="BBA/BBAR1A0/"
    r=json.loads(z.read(b+"receipt.json"))
    req(r["gate_order"]==["real_lean_mcp","direct_lean"] and g=={**r,"gate_order":["real_lean_mcp","direct_lean","output"]},"candidate to GREEN receipt")
    req(s["head"]==head and s["baseline_commit"]==ROOT and s["baseline_tree_preserved"] is True and s["records"]==[g] and s["winners"]=={"BBA":c["source_sha256"]},"summary binding")
    req(g["source_head"]==head and g["blob"]==c["source_blob"] and g["sha256"]==c["source_sha256"] and g["mcp_gate"]==g["direct_gate"]=="SUCCESS" and g["mcp_called"] is True and g["direct_called"] is True and g["exit_code"]==0,"ordered evaluation")
    req(g["status"]=="DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY" and g["mcp_audit"]==g["direct_audit"],"audit roles")
    a=g["mcp_audit"]
    req(a["axioms"]==expect and a["audited_declarations"]==decl and a["error_count"]==a["warning_count"]==0 and a["sorryAx"] is False,"all declaration axioms")
    for k,n in (("full_source_evaluation","full-source-evaluation.json"),("direct_full_source_evaluation","direct-full-source-evaluation.json")):
        v=g[k]
        req(v==json.loads(z.read(b+n)) and v["complete"] is True and v["terminal"] is True and v["accounted_declarations"]==v["expected_declarations"]==5 and v["source_sha256"]==c["source_sha256"] and not v["all_diagnostics"],"full observation")
        req([x["name"] for x in v["rows"]]==decl and {x["name"]:x["axioms"] for x in v["rows"]}==expect and all(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and not x["diagnostics"] for x in v["rows"]),"full declaration coverage")
    req(hashmember(z,b+"direct.log")==g["direct_log_sha256"],"direct log binding")
    req(s["independent_ci_success"] is False and s["source_promoted"] is False and s["mcp_client_starts"]==1 and 2<=s["mcp_calls"]<=24,"candidate-only receipt role")
    return g
def main():
    out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True)
    tmp=Path(os.environ["RUNNER_TEMP"])/"bba-byte-audit-input"; tmp.mkdir(exist_ok=False)
    req(gt("rev-parse","HEAD")==os.environ["EXACT_HEAD"] and gt("rev-parse",ROOT+"^{tree}")==TREE and gt("rev-parse","HEAD:MGAP4D")==MATH and gt("rev-parse",NEW+"^{tree}")==NEW_TREE,"audit root and math tree")
    req(gt("rev-parse","HEAD^")==ROOT,"audit-only direct child")
    cbytes=git("show",NEW+":"+FIX); c=json.loads(cbytes)
    req(blob(cbytes)=="ef8c69cc24455b9232f3c8f9f3ddbbe2e9af8c29" and c["root"]==ROOT and c["root_tree"]==TREE and c["head"]==OLD and gt("rev-parse",OLD+"^{tree}")==c["head_tree"],"fixed historical binding")
    req((c["run"],c["job"],c["artifact"])==(OLD_RUN,OLD_JOB,OLD_ART),"old IDs")
    pack=git("show",OLD+":"+PACK); p=json.loads(pack)
    req(pack==git("show",NEW+":"+PACK) and blob(pack)==c["pack_blob"] and H(pack)==c["pack_sha256"],"fixed pack bytes")
    src=git("show",OLD+":"+SOURCE)
    req(src==git("show",NEW+":"+SOURCE) and blob(src)==c["source_blob"] and H(src)==c["source_sha256"],"Git source bytes")
    decl=p["groups"][0]["declarations"]; expect={n:STD for n in decl}
    req(len(decl)==len(set(decl))==5,"fixed declaration inventory")
    cfg=p["codeai_repair"]; par=cfg["parent"]; pub=cfg["baseline_ci"]
    req(p["baseline_commit"]==ROOT and p["baseline_mgap4d_tree"]==MATH and pub["publication_run"]==49476026718,"parent root")
    common=["Exact root, fixed candidate and source preflight","Verify actual canonical publication and historical parent archives","Reobserve parent eight axioms and explicitly build unchanged import targets","Actual same-session Lean MCP full-source observation then direct Lean"]
    oj=job(OLD_RUN,OLD_JOB,OLD,common+["Preserve complete Sandbox success or obstruction evidence"])
    nj=job(NEW_RUN,NEW_JOB,NEW,common+["Bind actual R1 Sandbox archive and distinct runner before fresh evaluation","Compare independent 5 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    req(oj["runner_id"]!=nj["runner_id"] and oj["runner_name"]!=nj["runner_name"],"distinct actual runners")
    op,np=tmp/"old.zip",tmp/"new.zip"
    download(op,OLD_ART,OLD_RUN,OLD,c["zip_sha256"],c["bytes"])
    download(np,NEW_ART,NEW_RUN,NEW,NEW_SHA,NEW_BYTES)
    with zipfile.ZipFile(op) as oz,zipfile.ZipFile(np) as nz:
        oc,nc=crc(oz,"Sandbox"),crc(nz,"independent")
        req(oc==c["members"],"old count")
        receipt=nz.read("independent-receipt.json"); ir=json.loads(receipt)
        req(ir["schema"]=="BBA_R1_INDEPENDENT_V1" and ir["root"]==ir["prior_root"]==ROOT and ir["root_tree"]==TREE and ir["head"]==NEW and ir["prior_head"]==OLD,"independent receipt root")
        req(ir["run"]==str(NEW_RUN) and ir["job"]==NEW_JOB and ir["prior_run"]==OLD_RUN and ir["prior_job"]==OLD_JOB and ir["prior_runner_id"]==oj["runner_id"] and ir["runner_id"]==nj["runner_id"] and ir["prior_runner"]==oj["runner_name"] and ir["runner"]==nj["runner_name"],"actual runner receipt")
        req(ir["source_sha256"]==H(src) and ir["source_blob"]==blob(src) and ir["publication_run"]==pub["publication_run"] and ir["declarations"]==ir["theorems"]==5 and ir["definitions"]==0 and ir["axioms"]==expect and ir["candidate_bytes_match"] is True and ir["independent_ci_success"] is True and ir["source_promoted"] is False and ir["olean_equality_required"] is False,"independent receipt scope")
        files=ir["files"]; req(set(nz.namelist())=={"independent-receipt.json"}|set(files) and "independent-receipt.json" not in files,"independent receipt complete inventory")
        for n,h in files.items(): req(hashmember(nz,n)==h,"independent file hash "+n)
        oldkeys={"fixed-pack.json":"pack_sha256","GREEN/BBA.lean":"source_sha256","summary.json":"summary_sha256","GREEN/receipt.json":"receipt_sha256","BBA/BBAR1A0/receipt.json":"candidate_receipt_sha256","BBA/BBAR1A0/full-source-evaluation.json":"mcp_diagnostics_sha256","BBA/BBAR1A0/direct-full-source-evaluation.json":"direct_diagnostics_sha256","BBA/BBAR1A0/direct.log":"direct_log_sha256"}
        for n,k in oldkeys.items(): req(hashmember(oz,n)==c[k],"old fixed hash "+n)
        for n,h in c["extra_member_hashes"].items(): req(hashmember(oz,n)==h,"old extra hash "+n)
        for z,head in [(oz,OLD),(nz,NEW)]:
            req(z.read("fixed-pack.json")==pack and z.read("fixed-head.txt").decode().strip()==head and z.read("GREEN/BBA.lean")==z.read("BBA/BBAR1A0/Candidate.lean")==src,"archived source exact binding")
        og,ng=record(oz,OLD,c,decl,expect),record(nz,NEW,c,decl,expect)
        req(og["mcp_audit"]==og["direct_audit"]==ng["mcp_audit"]==ng["direct_audit"] and og==json.loads(nz.read("sandbox-r1-receipt.json")),"all four axiom audits")
        hist=json.loads(nz.read("sandbox-r1-history.json"))
        req(hist["verified"] is True and hist["runner_id"]==oj["runner_id"] and hist["runner"]==oj["runner_name"] and hist["run"]==OLD_RUN and hist["job"]==OLD_JOB and hist["source_sha256"]==H(src) and hist["zip_sha256"]==c["zip_sha256"] and hist["members"]==oc and hist["nested_exact"]==4,"old history receipt")
        req(set(n for n in oz.namelist() if n.endswith(".zip"))==set(PARENT) and set(n for n in nz.namelist() if n.endswith(".zip"))==set(PARENT)|{"sandbox-r1.zip"},"nested inventory")
        with nz.open("sandbox-r1.zip") as a,op.open("rb") as b: req(same(a,b),"embedded original Sandbox exact bytes")
        expected={"baz-formal-leaf.zip":par["formal_leaf_zip_sha256"],"baz-independent.zip":par["independent_zip_sha256"],"baz-publication.zip":pub["publication_zip_sha256"],"baz-sandbox.zip":par["sandbox_zip_sha256"]}
        sizes={"baz-formal-leaf.zip":par["formal_leaf_zip_bytes"],"baz-independent.zip":par["independent_zip_bytes"],"baz-publication.zip":pub["publication_zip_bytes"],"baz-sandbox.zip":par["sandbox_zip_bytes"]}
        parents={}
        for n in PARENT:
            with oz.open(n) as a,nz.open(n) as b: req(same(a,b),"shared parent bytes "+n)
            nested=tmp/n
            with nz.open(n) as a,nested.open("wb") as b: shutil.copyfileobj(a,b)
            req(hashfile(nested)==expected[n] and nested.stat().st_size==sizes[n],"fixed parent hash and size "+n)
            with zipfile.ZipFile(nested) as z: parents[n]={"sha256":expected[n],"bytes":sizes[n],"members_crc":crc(z,n)}
            nested.unlink()
        result={"schema":"BBA_R1_INDEPENDENT_BYTE_AUDIT_V1","canonical":ROOT,"canonical_tree":TREE,"math_tree":MATH,"independent_head":NEW,"run":NEW_RUN,"job":NEW_JOB,"artifact":NEW_ART,"bytes":NEW_BYTES,"zip_sha256":NEW_SHA,"receipt_sha256":H(receipt),"sandbox_run":OLD_RUN,"sandbox_job":OLD_JOB,"sandbox_artifact":OLD_ART,"sandbox_zip_sha256":c["zip_sha256"],"sandbox_runner":oj["runner_id"],"independent_runner":nj["runner_id"],"source_blob":blob(src),"source_sha256":H(src),"independent_members_crc":nc,"receipt_hashes_verified":len(files),"nested_crc":5,"shared_nested_exact":4,"embedded_sandbox_exact_downloaded_bytes":True,"sandbox_members_crc":oc,"parents":parents,"source_bytes_match_all_four_and_git":True,"old_and_new_green_receipt_roles_checked":True,"all_four_axiom_audits_equal":True,"declarations":5,"axioms":STD,"errors":0,"warnings":0,"sorryAx":False,"independent_ci_success":True,"formal_integration":False,"audit_head":os.environ["EXACT_HEAD"],"audit_run":os.environ["GITHUB_RUN_ID"],"scope":"Actual separate GitHub Actions run downloaded both original archives, checked byte contents, CRCs and receipts; no fresh Lean evaluation or source promotion."}
        (out/"independent-byte-audit.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
        print("BBA_BYTE_AUDIT_SUCCESS "+json.dumps(result,sort_keys=True),flush=True)
if __name__=="__main__":
    try: main()
    except Exception as e:
        out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True)
        (out/"obstruction.json").write_text(json.dumps({"success":False,"error":str(e),"audit_head":os.environ.get("EXACT_HEAD"),"audit_run":os.environ.get("GITHUB_RUN_ID")},indent=2)+"\n")
        raise
