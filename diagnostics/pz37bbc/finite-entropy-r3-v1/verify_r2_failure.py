#!/usr/bin/env python3
"""Re-audit actual R2 obstruction ZIP and exact repair scope. Original artifact remains intact."""
import hashlib,json,os,re,subprocess,sys,urllib.request,zipfile
from pathlib import Path
p=json.loads(Path(os.environ["PACK"]).read_text())
cfg=p["codeai_repair"]; old=cfg["previous_failure_r2"]
d=Path(sys.argv[1]); d.mkdir(parents=True,exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def git(*args): return subprocess.check_output(["git",*args])
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def fh(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1024*1024),b""): h.update(b)
    return h.hexdigest()
def filehash(p):
    with p.open("rb") as f:return fh(f)
def api(path):
    q=urllib.request.Request(os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+path,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"bbc-r2-failure-audit"})
    with urllib.request.urlopen(q,timeout=120) as r:return json.load(r)
r=api("/actions/runs/"+str(old["run"]))
req(r["head_sha"]==old["head"] and r["event"]=="pull_request" and r["status"]=="completed" and r["conclusion"]=="failure","actual R2 failure")
j=api("/actions/jobs/"+str(old["job"]))
req(j["run_id"]==old["run"] and j["conclusion"]=="failure","R2 exact job")
steps={s["name"]:s["conclusion"] for s in j["steps"]}
req(steps["Actual same-session Lean MCP full-source observation then direct Lean"]=="failure" and steps["Preserve complete Sandbox success or obstruction evidence"]=="success","R2 candidate failure/evidence preservation")
m=api("/actions/artifacts/"+str(old["artifact"]))
req(not m["expired"] and m["workflow_run"]["id"]==old["run"] and m["workflow_run"]["head_sha"]==old["head"] and m["digest"]=="sha256:"+old["zip_sha256"] and m["size_in_bytes"]==old["zip_bytes"],"R2 artifact metadata")
# Avoid duplicating the already preserved 820 MB failed archive in every descendant.
# Actual bytes are downloaded and completely checked; fixed receipt and diagnostics are retained.
zpath=Path(os.environ["RUNNER_TEMP"])/"bbc-r2-original.zip"
subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","1200","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(old["artifact"])+"/zip","-o",str(zpath)],check=True)
req(zpath.stat().st_size==old["zip_bytes"] and filehash(zpath)==old["zip_sha256"],"R2 ZIP actual bytes")
src=git("show",old["head"]+":diagnostics/pz37bbc/finite-entropy-r2-v1/candidate.lean.txt")
pack=git("show",old["head"]+":diagnostics/pz37bbc/finite-entropy-r2-v1/pack-r2.json")
new=Path(p["groups"][0]["candidates"][0]["path"]).read_bytes()
req(blob(src)==old["source_blob"] and H(src)==old["source_sha256"] and blob(pack)==old["pack_blob"],"R2 exact Git objects")
decl=lambda b: re.findall(rb"(?m)^theorem [\s\S]*? := by$",b)
req(decl(src)==decl(new) and len(decl(src))==10 and blob(new)==p["groups"][0]["candidates"][0]["blob"],"ten unchanged theorem statements")
old_line="        have h := (p4Q2PZ37BBC_clip_pointwise (u U)).sub tendsto_const_nhds".encode()
new_line="        have hc : Tendsto (fun _ : ℕ => u U) atTop (𝓝 (u U)) :=\n          tendsto_const_nhds\n        have h := (p4Q2PZ37BBC_clip_pointwise (u U)).sub hc".encode()
req(src.count(old_line)==1 and src.replace(old_line,new_line)==new,"exact single constant-sequence repair")
with zipfile.ZipFile(zpath) as z:
    names=z.namelist()
    req(len(names)==len(set(names)) and z.testzip() is None,"all old member CRCs")
    req(z.read("fixed-pack.json")==pack and z.read("fixed-head.txt").decode().strip()==old["head"],"R2 archive root/pack")
    raw=z.read("summary.json"); s=json.loads(raw)
    req(s["head"]==old["head"] and s["baseline_commit"]==p["baseline_commit"] and s["baseline_tree_preserved"] is True and not s["winners"] and s["independent_ci_success"] is False and s["source_promoted"] is False and len(s["records"])==1,"R2 summary")
    a=s["records"][0]
    req(a["status"]=="MCP_OBSTRUCTION" and a["mcp_gate"]=="HOLD" and a["direct_called"] is False and a["gate_order"]==["real_lean_mcp"] and a["blob"]==old["source_blob"] and a["sha256"]==old["source_sha256"],"R2 obstruction exact scope")
    cov=a["full_source_evaluation"]
    req(cov["complete"] is True and cov["terminal"] is True and len(cov["rows"])==10 and cov["accounted_declarations"]==10,"R2 terminal coverage")
    errors=[x for x in cov["all_diagnostics"] if x["severity"]=="error"]
    req(len(cov["all_diagnostics"])==len(errors)==4 and sorted(x["line"] for x in errors)==old["diagnostic_lines"],"R2 exact four diagnostics")
    req(sum(x["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" for x in cov["rows"])==old["observed_standard_only"],"R2 standard observation scope")
    req(z.read("BBC/BBCR2A0/Candidate.lean")==src,"R2 evaluated source bytes")
    receipt=json.loads(z.read("BBC/BBCR2A0/receipt.json"))
    req(receipt==a,"R2 candidate receipt binding")
    internal=json.loads(z.read("internal-obstruction.json"))
    req(internal["record"]==a and internal["source_sha256"]==H(src) and internal["independent_ci_success"] is False,"R2 obstruction receipt")
    req(json.loads(z.read("BBC/BBCR2A0/full-source-evaluation.json"))==cov,"R2 full diagnostic binding")
    nested=[n for n in names if n.endswith(".zip")]
    req(set(nested)=={"bba-publication.zip","bba-formal-leaf.zip","bba-independent.zip","bba-sandbox.zip"},"R2 parent archive inventory")
    shared={}
    for n in nested:
        fresh=d/n
        with z.open(n) as f: v=fh(f)
        req(fresh.is_file() and v==filehash(fresh),"R2 fresh parent SHA-256 "+n)
        shared[n]=v
    req(z.read("r1-failure-audit.json")== (d/"r1-failure-audit.json").read_bytes() and z.read("r1-failure-summary.json")== (d/"r1-failure-summary.json").read_bytes(),"R2 embedded R1 audit and summary exactly match freshly reaudited R1")
    result={"schema":"BBC_R2_OBSTRUCTION_REAUDIT_V1","verified":True,"head":old["head"],"run":old["run"],"job":old["job"],"artifact":old["artifact"],"bytes":old["zip_bytes"],"zip_sha256":old["zip_sha256"],"members_crc":len(names),"source_sha256":H(src),"summary_sha256":H(raw),"diagnostic_lines":old["diagnostic_lines"],"standard_only":8,"theorem_statements_unchanged":10,"shared_parent_sha256":shared,"direct_called":False,"source_promoted":False,"original_archive_retained_as_fixed_artifact":True,"exact_single_repair":True,"prior_r1_receipt_exact":True}
    (d/"r2-failure-summary.json").write_bytes(raw)
    (d/"r2-failure-audit.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("BBC_R2_FAILURE_REAUDIT_SUCCESS "+json.dumps(result,sort_keys=True))
zpath.unlink()
