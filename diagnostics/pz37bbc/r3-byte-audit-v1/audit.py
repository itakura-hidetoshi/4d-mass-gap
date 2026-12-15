#!/usr/bin/env python3
"""Actual archived BBC R3 byte audit; no fresh Lean evaluation or promotion."""
import hashlib, json, os, pathlib, shutil, subprocess, sys, urllib.request, zipfile
from pathlib import Path
ROOT="e1bb9ae6ae92af1d9039d16e0028451b1693d1fa"
TREE="d192cda04adf40a2fc82de10e7c0e3a8efe93705"
MATH="850af6a4d53b5958a3dd6d0d5eae27c022a442a6"
OLD="c27205c79fface260efdcaae1770210c3df156f4"
NEW="dd544d79f6e20fc37b977e1ab5aaf40ff45065ed"
NEW_TREE="bc919b42a2549209d867d5a9dd9666f0b7fdc10b"
SOURCE="diagnostics/pz37bbc/finite-entropy-r3-v1/candidate.lean.txt"
PACK="diagnostics/pz37bbc/finite-entropy-r3-v1/pack-r3.json"
FIX="diagnostics/pz37bbc/r3-independent-v1/fixed-sandbox.json"
OLD_RUN,OLD_JOB,OLD_ART=49503668401,152400214435,16861318705
NEW_RUN,NEW_JOB,NEW_ART=49505973326,152408117288,16863475439
NEW_SHA="6e70245aa05ee5bb11e40c78fb84017cac28e4c6f13ae372f0a1b4c3bcb4d192"
NEW_BYTES=1642164225
PARENT=["bba-formal-leaf.zip","bba-independent.zip","bba-publication.zip","bba-sandbox.zip"]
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
    q=urllib.request.Request(os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bbc-byte-audit"})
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
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","1200","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(aid)+"/zip","-o",str(p)],check=True)
    req(p.stat().st_size==size and hashfile(p)==digest,"downloaded bytes")
def crc(z,scope):
    names=z.namelist()
    req(len(names)==len(set(names)) and all(not n.endswith("/") for n in names) and z.testzip() is None,"CRC/inventory "+scope)
    return len(names)
def record(z,head,c,decl,expect):
    raw=z.read("GREEN/receipt.json"); g=json.loads(raw)
    s=json.loads(z.read("summary.json")); b="BBC/BBCR3A0/"
    r=json.loads(z.read(b+"receipt.json"))
    req(r["gate_order"]==["real_lean_mcp","direct_lean"] and g=={**r,"gate_order":["real_lean_mcp","direct_lean","output"]},"candidate to GREEN receipt")
    req(s["head"]==head and s["baseline_commit"]==ROOT and s["baseline_tree_preserved"] is True and s["records"]==[g] and s["winners"]=={"BBC":c["source_sha256"]},"summary binding")
    req(g["source_head"]==head and g["blob"]==c["source_blob"] and g["sha256"]==c["source_sha256"] and g["mcp_gate"]==g["direct_gate"]=="SUCCESS" and g["mcp_called"] is True and g["direct_called"] is True and g["exit_code"]==0,"ordered evaluation")
    req(g["status"]=="DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY" and g["mcp_audit"]==g["direct_audit"],"audit roles")
    a=g["mcp_audit"]
    req(a["axioms"]==expect and a["audited_declarations"]==decl and a["error_count"]==a["warning_count"]==0 and a["sorryAx"] is False,"all declaration axioms")
    for k,n in (("full_source_evaluation","full-source-evaluation.json"),("direct_full_source_evaluation","direct-full-source-evaluation.json")):
        v=g[k]
        req(v==json.loads(z.read(b+n)) and v["complete"] is True and v["terminal"] is True and v["accounted_declarations"]==v["expected_declarations"]==10 and v["source_sha256"]==c["source_sha256"] and not v["all_diagnostics"],"full observation")
        req([x["name"] for x in v["rows"]]==decl and {x["name"]:x["axioms"] for x in v["rows"]}==expect and all(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and not x["diagnostics"] for x in v["rows"]),"full declaration coverage")
    req(hashmember(z,b+"direct.log")==g["direct_log_sha256"],"direct log binding")
    req(s["independent_ci_success"] is False and s["source_promoted"] is False and s["mcp_client_starts"]==1 and 2<=s["mcp_calls"]<=24,"candidate-only receipt role")
    return g
def main():
    out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True)
    tmp=Path(os.environ["RUNNER_TEMP"])/"bbc-byte-audit-input"; tmp.mkdir(exist_ok=False)
    req(gt("rev-parse","HEAD")==os.environ["EXACT_HEAD"] and gt("rev-parse",ROOT+"^{tree}")==TREE and gt("rev-parse","HEAD:MGAP4D")==MATH and gt("rev-parse",NEW+"^{tree}")==NEW_TREE,"audit root and math tree")
    req(gt("rev-parse","HEAD^")==ROOT,"audit-only direct child")
    observed=json.loads((Path(__file__).parent/"observed-log.json").read_text())
    cbytes=git("show",NEW+":"+FIX); c=json.loads(cbytes)
    req(blob(cbytes)=="e5119d5328d61d2766936a8659fe14be297f9456" and c["root"]==ROOT and c["root_tree"]==TREE and c["head"]==OLD and gt("rev-parse",OLD+"^{tree}")==c["head_tree"],"fixed historical binding")
    req((c["run"],c["job"],c["artifact"])==(OLD_RUN,OLD_JOB,OLD_ART),"old IDs")
    pack=git("show",OLD+":"+PACK); p=json.loads(pack)
    req(pack==git("show",NEW+":"+PACK) and blob(pack)==c["pack_blob"],"fixed pack bytes")
    src=git("show",OLD+":"+SOURCE)
    req(src==git("show",NEW+":"+SOURCE) and blob(src)==c["source_blob"] and H(src)==c["source_sha256"],"Git source bytes")
    decl=p["groups"][0]["declarations"]; expect={n:STD for n in decl}
    req(len(decl)==len(set(decl))==10,"fixed declaration inventory")
    cfg=p["codeai_repair"]; par=cfg["parent"]; pub=cfg["baseline_ci"]
    req(p["baseline_commit"]==ROOT and p["baseline_mgap4d_tree"]==MATH and pub["publication_run"]==49490885088,"parent root")
    common=["Exact root, fixed candidate and source preflight","Verify actual canonical publication and historical parent archives","Reaudit exact R1 failure bytes and unchanged theorem statements","Reaudit exact R2 failure bytes and single proof-body repair","Restore pinned R14 evaluator and test fixed CodeAI boundary","Reobserve BBA five and support eight axioms and explicitly build unchanged import targets","Actual same-session Lean MCP full-source observation then direct Lean"]
    oj=job(OLD_RUN,OLD_JOB,OLD,common+["Preserve complete Sandbox success or obstruction evidence"])
    nj=job(NEW_RUN,NEW_JOB,NEW,common+["Bind actual R3 Sandbox archive and distinct runner before fresh evaluation","Compare independent 10 declarations and actual separate runner","Preserve complete independent success or obstruction evidence"])
    req(oj["runner_id"]==observed["old_runner_id"] and oj["runner_id"]!=nj["runner_id"] and oj["runner_name"]!=nj["runner_name"],"distinct actual runners")
    op,np=tmp/"old.zip",tmp/"new.zip"
    download(op,OLD_ART,OLD_RUN,OLD,c["zip_sha256"],c["bytes"])
    download(np,NEW_ART,NEW_RUN,NEW,NEW_SHA,NEW_BYTES)
    with zipfile.ZipFile(op) as oz,zipfile.ZipFile(np) as nz:
        oc,nc=crc(oz,"Sandbox"),crc(nz,"independent")
        req(oc==observed["old_member_count"],"old count")
        receipt=nz.read("independent-receipt.json"); ir=json.loads(receipt)
        req(ir["schema"]=="BBC_R3_INDEPENDENT_V1" and ir["root"]==ir["prior_root"]==ROOT and ir["root_tree"]==TREE and ir["head"]==NEW and ir["prior_head"]==OLD,"independent receipt root")
        req(ir["run"]==str(NEW_RUN) and ir["job"]==NEW_JOB and ir["prior_run"]==OLD_RUN and ir["prior_job"]==OLD_JOB and ir["prior_runner_id"]==oj["runner_id"] and ir["runner_id"]==nj["runner_id"] and ir["prior_runner"]==oj["runner_name"] and ir["runner"]==nj["runner_name"],"actual runner receipt")
        req(ir["source_sha256"]==H(src) and ir["source_blob"]==blob(src) and ir["publication_run"]==pub["publication_run"] and ir["declarations"]==ir["theorems"]==10 and ir["definitions"]==0 and ir["axioms"]==expect and ir["candidate_bytes_match"] is True and ir["independent_ci_success"] is True and ir["source_promoted"] is False and ir["olean_equality_required"] is False,"independent receipt scope")
        files=ir["files"]; req(set(nz.namelist())=={"independent-receipt.json"}|set(files) and "independent-receipt.json" not in files,"independent receipt complete inventory")
        for n,h in files.items(): req(hashmember(nz,n)==h,"independent file hash "+n)
        old_hashes=observed["old_members"]
        req(set(oz.namelist())==set(old_hashes),"exact old member inventory")
        for n,h in old_hashes.items(): req(hashmember(oz,n)==h,"old observed hash "+n)
        req(json.loads(oz.read("summary.json"))==c["observed_summary"] and json.loads(nz.read("summary.json"))==observed["independent_summary"],"archive summary matches fixed observed logs")
        stable=["r1-failure-audit.json","r1-failure-summary.json","r2-failure-audit.json","r2-failure-summary.json","draft-root-binding.json","parent-history-receipt.json","publication-receipt.json","bbc-support-reobservation.json"]
        for n in stable: req(oz.read(n)==nz.read(n),"deterministic historical receipt "+n)
        r1=json.loads(oz.read("r1-failure-audit.json")); r2=json.loads(oz.read("r2-failure-audit.json"))
        for x,key in [(r1,"previous_failure"),(r2,"previous_failure_r2")]:
            prev=cfg[key]
            req(x["verified"] is True and x["head"]==prev["head"] and x["zip_sha256"]==prev["zip_sha256"] and x["source_sha256"]==prev["source_sha256"] and x["diagnostic_lines"]==prev["diagnostic_lines"] and x["theorem_statements_unchanged"]==10,"fixed failure audit "+key)
        req(r2["exact_single_repair"] is True and r2["prior_r1_receipt_exact"] is True and ir["historical_failure_receipts_exact"] is True,"exact R1/R2 repair evidence")
        req(ir["old_sandbox_member_count"]==oc and ir["old_sandbox_sha256"]==c["zip_sha256"] and ir["shared_nested_exact"]==4,"independent archive ancestry")
        for z,head in [(oz,OLD),(nz,NEW)]:
            req(z.read("fixed-pack.json")==pack and z.read("fixed-head.txt").decode().strip()==head and z.read("GREEN/BBC.lean")==z.read("BBC/BBCR3A0/Candidate.lean")==src,"archived source exact binding")
        og,ng=record(oz,OLD,c,decl,expect),record(nz,NEW,c,decl,expect)
        req(og["mcp_audit"]==og["direct_audit"]==ng["mcp_audit"]==ng["direct_audit"] and og==json.loads(nz.read("sandbox-r3-receipt.json")),"all four axiom audits")
        hist=json.loads(nz.read("sandbox-r3-history.json"))
        req(hist["verified"] is True and hist["runner_id"]==oj["runner_id"] and hist["runner"]==oj["runner_name"] and hist["run"]==OLD_RUN and hist["job"]==OLD_JOB and hist["source_sha256"]==H(src) and hist["zip_sha256"]==c["zip_sha256"] and hist["members"]==oc and hist["nested_exact"]==4 and hist["files"]==old_hashes,"old history receipt and all member hashes")
        req(set(n for n in oz.namelist() if n.endswith(".zip"))==set(PARENT) and set(n for n in nz.namelist() if n.endswith(".zip"))==set(PARENT)|{"sandbox-r3.zip"},"nested inventory")
        with nz.open("sandbox-r3.zip") as a,op.open("rb") as b: req(same(a,b),"embedded original Sandbox exact bytes")
        expected={"bba-formal-leaf.zip":par["formal_leaf_zip_sha256"],"bba-independent.zip":par["independent_zip_sha256"],"bba-publication.zip":pub["publication_zip_sha256"],"bba-sandbox.zip":par["sandbox_zip_sha256"]}
        sizes={"bba-formal-leaf.zip":par["formal_leaf_zip_bytes"],"bba-independent.zip":par["independent_zip_bytes"],"bba-publication.zip":pub["publication_zip_bytes"],"bba-sandbox.zip":par["sandbox_zip_bytes"]}
        parents={}
        for n in PARENT:
            with oz.open(n) as a,nz.open(n) as b: req(same(a,b),"shared parent bytes "+n)
            nested=tmp/n
            with nz.open(n) as a,nested.open("wb") as b: shutil.copyfileobj(a,b)
            req(hashfile(nested)==expected[n] and nested.stat().st_size==sizes[n],"fixed parent hash and size "+n)
            with zipfile.ZipFile(nested) as z: parents[n]={"sha256":expected[n],"bytes":sizes[n],"members_crc":crc(z,n)}
            nested.unlink()
        result={"schema":"BBC_R3_INDEPENDENT_BYTE_AUDIT_V1","canonical":ROOT,"canonical_tree":TREE,"math_tree":MATH,"independent_head":NEW,"run":NEW_RUN,"job":NEW_JOB,"artifact":NEW_ART,"bytes":NEW_BYTES,"zip_sha256":NEW_SHA,"receipt_sha256":H(receipt),"sandbox_run":OLD_RUN,"sandbox_job":OLD_JOB,"sandbox_artifact":OLD_ART,"sandbox_zip_sha256":c["zip_sha256"],"sandbox_runner":oj["runner_id"],"independent_runner":nj["runner_id"],"source_blob":blob(src),"source_sha256":H(src),"independent_members_crc":nc,"receipt_hashes_verified":len(files),"nested_crc":5,"shared_nested_exact":4,"embedded_sandbox_exact_downloaded_bytes":True,"sandbox_members_crc":oc,"sandbox_member_hashes_verified":len(old_hashes),"historical_failure_receipts_exact":True,"r1_failure_members_crc":r1["members_crc"],"r2_failure_members_crc":r2["members_crc"],"parents":parents,"source_bytes_match_all_four_and_git":True,"old_and_new_green_receipt_roles_checked":True,"all_four_axiom_audits_equal":True,"declarations":10,"axioms":STD,"errors":0,"warnings":0,"sorryAx":False,"independent_ci_success":True,"formal_integration":False,"audit_head":os.environ["EXACT_HEAD"],"audit_run":os.environ["GITHUB_RUN_ID"],"scope":"Actual separate GitHub Actions run downloaded both original archives, checked byte contents, CRCs and receipts; no fresh Lean evaluation or source promotion."}
        (out/"independent-byte-audit.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
        print("BBC_BYTE_AUDIT_SUCCESS "+json.dumps(result,sort_keys=True),flush=True)
if __name__=="__main__":
    try: main()
    except Exception as e:
        out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True)
        (out/"obstruction.json").write_text(json.dumps({"success":False,"error":str(e),"audit_head":os.environ.get("EXACT_HEAD"),"audit_run":os.environ.get("GITHUB_RUN_ID")},indent=2)+"\n")
        raise
