#!/usr/bin/env python3
"""Bind the successful exact canonical fallback to the independent AXD delta.
The earlier relay failure remains evidence. No failed relay is promoted.
Only the diagnostic route is repaired; mathematical target is unchanged.
"""
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path

P = Path(__file__).resolve().parent
PACK = json.loads((P / "pack-r1.json").read_text())
CFG = PACK["codeai_repair"]["baseline_ci"]
LEAF = "MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreeReindexingV5_PZ37AXD.lean"
MODULE = LEAF[:-5].replace("/", ".")
PREFIX = "MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_"
FORMAL = "formal/real-hilbert-uniform-coercive-strong-limit"
ROOT = os.environ.get("GITHUB_API_URL", "https://api.github.com").rstrip("/") + "/repos/" + os.environ.get("GITHUB_REPOSITORY", "itakura-hidetoshi/4d-mass-gap")
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}

def require(ok, reason):
    if not ok:
        raise RuntimeError("Infrastructure HOLD: " + reason)

def digest(b):
    return hashlib.sha256(b).hexdigest()

def api(path):
    req = urllib.request.Request(ROOT + path, headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(req, timeout=30) as response:
        return json.load(response)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def archive(run, head, aid, expected_digest, name):
    listing = api("/actions/runs/%d/artifacts" % run)["artifacts"]
    matches = [a for a in listing if a["id"] == aid and a["name"] == name and not a["expired"]]
    require(len(matches) == 1, "exact artifact missing")
    art = matches[0]
    require(art["digest"] == expected_digest and art["workflow_run"]["head_sha"] == head and art["workflow_run"]["id"] == run, "artifact binding mismatch")
    require(0 < art["size_in_bytes"] <= 8 * 1024 * 1024, "archive bound")
    req = urllib.request.Request(ROOT + "/actions/artifacts/%d/zip" % aid, headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json"})
    try:
        urllib.request.build_opener(NoRedirect()).open(req, timeout=30)
        raise RuntimeError("expected artifact redirect")
    except urllib.error.HTTPError as e:
        require(e.code in {301, 302, 303, 307, 308}, "artifact redirect unavailable")
        url = e.headers["Location"]
    u = urllib.parse.urlsplit(url)
    require(u.scheme == "https" and u.hostname and not u.username and not u.password, "bad signed archive URL")
    with urllib.request.urlopen(url, timeout=120) as stream:
        raw = stream.read(8 * 1024 * 1024 + 1)
    require(len(raw) == art["size_in_bytes"] and "sha256:" + digest(raw) == expected_digest, "archive bytes differ")
    z = zipfile.ZipFile(io.BytesIO(raw))
    require(len(z.infolist()) <= 32 and sum(i.file_size for i in z.infolist()) <= 32 * 1024 * 1024, "archive expansion bound")
    require(len(set(z.namelist())) == len(z.namelist()) and z.testzip() is None, "archive CRC/duplicate failure")
    return z

def success(obj):
    return obj["status"] == "completed" and obj["conclusion"] == "success"

def job(run, jid, name, steps):
    jobs = api("/actions/runs/%d/jobs" % run)["jobs"]
    matches = [j for j in jobs if j["id"] == jid and j["name"] == name and success(j)]
    require(len(matches) == 1, "exact successful job missing: " + name)
    j = matches[0]
    require(all(any(s["name"] == name and success(s) for s in j["steps"]) for name in steps), "required successful steps missing")
    return j

def audit(log):
    log = re.sub(r"\x1b\[[0-9;]*m", "", log)
    pattern = r"'(" + re.escape(PREFIX) + r"\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    pairs = re.findall(pattern, log)
    ans = {n: sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in pairs}
    require(len(pairs) == len(ans) == CFG["expected_audit_count"], "AXD audit missing or ambiguous")
    require(all(set(v) <= ALLOWED for v in ans.values()), "unexpected AXD axiom")
    require(not any(LEAF + ":" in line and re.search(r"\b(?:error|warning):", line) for line in log.splitlines()), "AXD diagnostic in build log")
    return ans

def prior_failure_audit():
    q = PACK["codeai_repair"]["prior_terminal_failure"]
    run = api("/actions/runs/%d" % q["run_id"])
    require(run["head_sha"] == q["head"] and run["status"] == "completed" and run["conclusion"] == "failure", "prior failed sandbox binding")
    jobs = api("/actions/runs/%d/jobs" % q["run_id"])["jobs"]
    require(any(j["id"] == q["job_id"] and j["status"] == "completed" and j["conclusion"] == "failure" for j in jobs), "prior failed job missing")
    with archive(q["run_id"], q["head"], q["artifact_id"], q["artifact_digest"], "warm-lean-reusable-evidence") as z:
        require(len(z.infolist()) == q["archive_entries"], "prior archive inventory")
        paths = {"source_sha256":"Candidate.lean","coverage_sha256":"full-source-evaluation.json","mcp_response_sha256":"mcp-observation-1.json","receipt_sha256":"receipt.json"}
        payload = {k:z.read("AXE/AXER1/"+p) for k,p in paths.items()}
        require(all(digest(b) == q[k] for k,b in payload.items()), "prior evidence digest differs")
    src = payload["source_sha256"]
    require(hashlib.sha1(b"blob "+str(len(src)).encode()+bytes([0])+src).hexdigest() == q["source_blob"] and len(src.decode().splitlines()) == q["source_lines"], "prior source binding")
    cov = json.loads(payload["coverage_sha256"])
    rec = json.loads(payload["receipt_sha256"])
    m = json.loads(payload["mcp_response_sha256"])["result"]
    body = json.loads(m["content"][0]["text"])
    require(body == m["structuredContent"]["result"] and body["partial"] is False and body["timed_out"] is False and body["success"] is False, "prior raw MCP terminal mismatch")
    require(rec["source_head"] == q["head"] and rec["sha256"] == q["source_sha256"] and rec["full_source_evaluation"] == cov, "prior receipt mismatch")
    require(cov["source_sha256"] == q["source_sha256"] and cov["complete"] is True and cov["terminal"] is True and cov["accounted_declarations"] == cov["expected_declarations"] == q["expected_declarations"] and cov["source_lines"] == q["source_lines"], "prior coverage incomplete")
    require(sorted(x["line"] for x in body["items"] if x["severity"] in ("error","warning")) == q["diagnostic_lines"] and sorted(x["line"] for x in cov["all_diagnostics"]) == q["diagnostic_lines"], "prior diagnostics differ")
    good = {x["name"]:x["axioms"] for x in cov["rows"] if x["status"] == "AXIOM_OBSERVED_STANDARD_ONLY"}
    direct = {x["name"] for x in cov["rows"] if x["status"] == "AXIOM_OBSTRUCTION" and x["diagnostics"]}
    dependency = {x["name"] for x in cov["rows"] if x["status"] == "AXIOM_OBSTRUCTION" and not x["diagnostics"]}
    require(len(good) == q["good"] and direct == set(q["direct"]) and dependency == set(q["dependency"]) and len(good)+len(direct)+len(dependency) == q["expected_declarations"], "prior declaration partition differs")
    require(all(set(v) <= ALLOWED for v in good.values()), "prior good axiom set invalid")
    raw_audit = {}
    for x in body["items"]:
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", x["message"])
        if m and x["severity"] == "info":
            raw_audit[m[1]] = sorted(a.strip() for a in (m[2] or "").split(",") if a.strip())
    require(len(raw_audit) == q["expected_declarations"] and raw_audit == {x["name"]:sorted(x["axioms"]) for x in cov["rows"]}, "prior raw axiom inventory differs")
    print("AXE_R1_PRIOR_EVIDENCE_SUCCESS 34/34 declarations, 29 good / 2 direct / 3 dependency; no replay", flush=True)
    return {"head":q["head"],"source_sha256":q["source_sha256"],"artifact_id":q["artifact_id"],"artifact_digest":q["artifact_digest"],"good_axioms":good,"direct":q["direct"],"dependency":q["dependency"]}

def select():
    base = PACK["baseline_commit"]
    run_id, jid = CFG["run_id"], CFG["job_id"]
    run = api("/actions/runs/%d" % run_id)
    require(run["id"] == run_id and run["head_sha"] == base and run["head_branch"] == FORMAL and run["event"] == "push" and run["name"] == "PR Lean Fast Check" and success(run), "canonical fallback not successful")
    require(api("/branches/" + FORMAL)["commit"]["sha"] == base, "canonical moved")
    commit = api("/git/commits/" + base)
    require(commit["tree"]["sha"] == CFG["baseline_tree"] if "baseline_tree" in CFG else commit["tree"]["sha"] == PACK["codeai_repair"]["baseline_tree"], "canonical tree differs")
    pr = api("/pulls/7486")
    require(pr["merged"] and pr["merge_commit_sha"] == base and pr["head"]["sha"] == CFG["certified_source_head"], "AXD PR binding differs")
    require([p["sha"] for p in commit["parents"]] == [pr["base"]["sha"], CFG["certified_source_head"]], "merged parents differ")
    job(run_id, jid, "Changed Lean fast check", ("Restore pinned Lean dependency cache", "Restore MGAP4D project olean cache", "Run changed Lean fast check", "Upload Lean fast-check diagnostics", "Check Lake cache is saveable", "Save MGAP4D project olean cache from trusted branches"))
    failed = [j for j in api("/actions/runs/%d/jobs" % run_id)["jobs"] if j["id"] == CFG["failed_relay_job"]]
    require(len(failed) == 1 and failed[0]["conclusion"] == "failure" and any(s["name"] == "Publish exact merged full cache without a second Lean build" and s["conclusion"] == "skipped" for s in failed[0]["steps"]), "failed relay evidence differs")
    proof_id = CFG["independent_run"]
    proof = api("/actions/runs/%d" % proof_id)
    require(proof["id"] == proof_id and proof["head_sha"] == CFG["certified_source_head"] and proof["head_branch"] == "formal/pz37axd-genuine-rooted-tree-reindexing-v5-r1-20261206" and proof["event"] == "pull_request" and proof["path"] == ".github/workflows/pr-lean-fast-check.yml" and success(proof), "independent CI binding differs")
    # GitHub can remove the PR association list after merge. Bind instead
    # to the immutable receipt, actual merged PR and both test-merge parents.
    require(not proof.get("pull_requests") or any(p["number"] == 7486 and p["head"]["sha"] == CFG["certified_source_head"] for p in proof["pull_requests"]), "nonempty PR association conflicts")
    test = api("/git/commits/" + CFG["test_merge"])
    require(test["tree"]["sha"] == commit["tree"]["sha"] and [p["sha"] for p in test["parents"]] == [p["sha"] for p in commit["parents"]], "test merge binding differs")
    job(proof_id, CFG["independent_job_id"], "Changed Lean fast check", ("Run changed Lean fast check", "Prepare independently checked added-leaf delta", "Publish certified added-leaf delta"))
    with archive(proof_id, CFG["certified_source_head"], CFG["independent_artifact"], CFG["independent_artifact_digest"], "lean-certified-leaf-delta-v1-47609541155-1") as z:
        raw = z.read("receipt.json")
        require(digest(raw) == CFG["independent_receipt_sha256"], "independent receipt hash")
        rec = json.loads(raw)
        require(rec["repository"] == "itakura-hidetoshi/4d-mass-gap" and rec["pr"] == 7486 and rec["attempt"] == proof["run_attempt"] and rec["head"] == CFG["certified_source_head"] and rec["run_id"] == proof_id and rec["test_merge"] == CFG["test_merge"] and rec["base"] == commit["parents"][0]["sha"] and rec["leaves"] == [LEAF], "independent receipt binding")
        require(rec["binding"]["tree"] == commit["tree"]["sha"] and rec["binding"]["math_tree"] == PACK["baseline_mgap4d_tree"], "independent mathematical tree binding")
        require(len(rec["files"]) == 8 and set(z.namelist()) == {"receipt.json"} | {"delta/" + x["path"] for x in rec["files"]}, "delta inventory")
        for f in rec["files"]:
            data = z.read("delta/" + f["path"])
            require(len(data) == f["size"] and digest(data) == f["sha256"], "delta file mismatch: " + f["path"])
        oleans = [f for f in rec["files"] if f["path"].endswith(".olean")]
        require(len(oleans) == 1 and oleans[0]["sha256"] == CFG["expected_olean_sha256"] and oleans[0]["size"] == CFG["expected_olean_bytes"], "independent module identity")
    with archive(run_id, base, CFG["failed_relay_artifact"], CFG["failed_relay_digest"], "lean-certified-merge-relay-v1-receipt") as z:
        require(z.namelist() == ["verified-receipt.json"], "failed relay publication unexpectedly present")
        raw = z.read("verified-receipt.json")
        require(digest(raw) == CFG["failed_relay_receipt_sha256"], "failed relay receipt hash")
        prior = json.loads(raw)
        require(prior["merged_commit"] == base and prior["pr"] == rec["pr"] and prior["head"] == rec["head"] and prior["test_merge"] == rec["test_merge"] and prior["run_id"] == rec["run_id"] and prior["independent_job_id"] == CFG["independent_job_id"] and prior["artifact_id"] == CFG["independent_artifact"] and prior["artifact_digest"] == CFG["independent_artifact_digest"] and prior["audit"] == rec["audit"] and prior["files"] == rec["files"] and prior["binding"] == rec["binding"], "verified-only receipt differs")
    with archive(run_id, base, CFG["artifact_id_at_submission"], CFG["artifact_digest_at_submission"], "lean-fast-check-log") as z:
        require(z.namelist() == ["lean-fast.log"], "fallback log archive inventory")
        raw = z.read("lean-fast.log")
        require(digest(raw) == CFG["fallback_log_sha256"], "fallback log hash")
        log = raw.decode()
        require("Build completed successfully (%d jobs)." % CFG["expected_build_jobs"] in log, "fallback build not complete")
        actual = audit(log)
        require(actual == rec["audit"], "fallback and independent axiom sets differ")
    receipt = {"run_id":run_id,"head_sha":base,"job_id":jid,"conclusion":"success",
               "artifact_id":CFG["artifact_id_at_submission"],"artifact_digest":CFG["artifact_digest_at_submission"],
               "publication":CFG["publication"],"independent_artifact_id":CFG["independent_artifact"],
               "independent_artifact_digest":CFG["independent_artifact_digest"],
               "failed_relay_artifact":CFG["failed_relay_artifact"],"audit":actual,
               "olean_sha256":CFG["expected_olean_sha256"],"olean_bytes":CFG["expected_olean_bytes"]}
    receipt["prior_terminal_failure"] = prior_failure_audit()
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        out.write("cache_receipt=" + json.dumps(receipt, separators=(",",":")) + "\n")
    print("AXD_EXACT_FALLBACK_EVIDENCE_SUCCESS 8 delta payloads, 34/34 audit sets; failed relay retained.", flush=True)

def verify_import(out):
    receipt = json.loads(os.environ["AXE_CACHE_RECEIPT"])
    require(receipt["head_sha"] == PACK["baseline_commit"] and receipt["publication"] == CFG["publication"] and receipt["job_id"] == CFG["job_id"] and receipt["independent_artifact_id"] == CFG["independent_artifact"], "runtime receipt binding")
    require(receipt["olean_sha256"] == CFG["expected_olean_sha256"] and receipt["olean_bytes"] == CFG["expected_olean_bytes"] and len(receipt["audit"]) == CFG["expected_audit_count"], "runtime receipt identity")
    module = Path(".lake/build/lib/lean") / (LEAF[:-5] + ".olean")
    require(module.is_file() and not module.is_symlink(), "restored AXD module missing")
    raw = module.read_bytes()
    observed = {"bytes":len(raw),"sha256":digest(raw),"expected_bytes":CFG["expected_olean_bytes"],"expected_sha256":CFG["expected_olean_sha256"],"cache_receipt":receipt}
    out.mkdir(parents=True, exist_ok=True)
    (out / "axd-restored-module-observation.json").write_text(json.dumps(observed, indent=2, sort_keys=True) + "\n")
    require(len(raw) == CFG["expected_olean_bytes"] and digest(raw) == CFG["expected_olean_sha256"], "restored AXD module differs from independently certified bytes; no overwrite")
    import_file = out / "AXDImportAudit.lean"
    import_file.write_text("import " + MODULE + "\n\n" + "".join("#print axioms " + name + "\n" for name in sorted(receipt["audit"])))
    result = subprocess.run(["lake", "env", "lean", str(import_file)], capture_output=True, text=True, timeout=300)
    log = result.stdout + result.stderr
    (out / "axd-import-audit.log").write_text(log)
    require(result.returncode == 0 and not re.search(r"\b(?:error|warning):", log), "import-only audit failed")
    actual = audit(log)
    require(actual == receipt["audit"], "import audit differs")
    require(digest(module.read_bytes()) == CFG["expected_olean_sha256"], "restored module changed during import")
    (out / "axd-import-audit.json").write_text(json.dumps({"head":receipt["head_sha"],"audit":actual,"olean_sha256":digest(raw),"olean_bytes":len(raw),"status":"SUCCESS"}, sort_keys=True, indent=2) + "\n")
    print("AXD_EXACT_INDEPENDENT_MODULE_IMPORT_SUCCESS 34/34", flush=True)

if __name__ == "__main__":
    if sys.argv[1:] == ["select"]:
        select()
    elif len(sys.argv) == 3 and sys.argv[1] == "verify-import":
        verify_import(Path(sys.argv[2]))
    else:
        raise SystemExit("expected select or verify-import OUT")
