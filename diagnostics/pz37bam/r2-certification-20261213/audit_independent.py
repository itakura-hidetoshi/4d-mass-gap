#!/usr/bin/env python3
"""Verify saved BAM independent CI evidence; no network, Lean, or external writes.

Metadata keys: run, lean_job, jobs, artifacts:{delta,log}, pr, pr_files,
formal_commit, test_merge_commit, base_commit, formal_tree, github_tree.
Values are raw GitHub REST objects; jobs and pr_files are arrays.
"""
import argparse
import hashlib
import json
import re
import stat
import zipfile
from pathlib import Path, PurePosixPath

REPO = "itakura-hidetoshi/4d-mass-gap"
BASE = "c3491fb8440ad4715a0f9ca1e3cd4ccf67fe99e4"
BASE_TREE = "c27c1774dfbdd497dd404bab9ef5858045c99c06"
HEAD = "914f87d779e91efbaddcac0ab406227d1335084d"
TEST = "de1a9e906e297bb0317f0503ba91eab13553353d"
TREE = "c7ac1645130b2607b0c8716623d4385d470be869"
MATH_TREE = "3569cab60a9f3ff6e505c0b1d98cce084ef13f5b"
SOURCE_BLOB = "19c3b6e7e27fdf21538d13c558ce738d34f823bc"
SOURCE_SHA = "93876da7f170e829f6b8f7f923fb156297ce4f1c82166e265143703f1886dc8f"
LEAF = "MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonTwoRefreshEntropyV5_PZ37BAM.lean"
NAMES = ["MGAP4D.MathlibAnalytic.p4Q2PZ37BAM_" + s for s in
         ("mean_cont", "mean_lower", "entropy_average", "two_refresh_entropy")]
STANDARD = ["Classical.choice", "Quot.sound", "propext"]
PIN = {"lean-toolchain": "6c7e31fffe3e03be3e0d7021acd9cd848e44db26",
       "lakefile.lean": "22126bb16f47cf92042d6166dd7b0daddd2ca1b3",
       "lake-manifest.json": "01260678b674ab241e753563e913c7ce9c6ba659"}
BINDING = {"tree": TREE, "math_tree": MATH_TREE,
           "root_lean": "036b534e283b84ef3d9ffb6d45f311213f5b4ecf",
           "cache_version": "1132f06ca00d7c3f88a49cfb0b1aca1a4b16be9c", "pins": PIN}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def green(x):
    return x.get("status") == "completed" and x.get("conclusion") == "success"

def archive(path, meta, name, run):
    raw = path.read_bytes()
    require(meta["name"] == name and meta["expired"] is False, "artifact identity/expiry")
    require(len(raw) == meta["size_in_bytes"] and "sha256:" + sha(raw) == meta["digest"], "artifact bytes/digest")
    origin = meta["workflow_run"]
    require(origin["id"] == run["id"] and origin["head_sha"] == HEAD, "artifact run/head")
    require(origin["repository_id"] == origin["head_repository_id"] == run["repository"]["id"], "artifact repository")
    z = zipfile.ZipFile(path)
    require(z.testzip() is None, "ZIP CRC")
    names = z.namelist()
    require(len(names) == len(set(names)), "duplicate ZIP entry")
    for i in z.infolist():
        p = PurePosixPath(i.filename)
        require(not p.is_absolute() and ".." not in p.parts and "\\" not in i.filename and not i.is_dir(), "ZIP path")
        require(not stat.S_ISLNK(i.external_attr >> 16), "ZIP symlink")
    return z

def audit(args):
    m = json.loads(args.metadata.read_text())
    sandbox_raw = args.sandbox_audit.read_bytes()
    sandbox = json.loads(sandbox_raw)
    expected_axioms = {name: STANDARD for name in NAMES}
    require(sandbox["status"] == "VERIFIED_SANDBOX_EVIDENCE" and sandbox["runner_id"] == 1000449310, "Sandbox audit")
    require(sandbox["source_blob"] == SOURCE_BLOB and sandbox["source_sha256"] == SOURCE_SHA and sandbox["axioms"] == expected_axioms, "Sandbox source/axioms")
    require(sandbox["errors"] == sandbox["warnings"] == sandbox["sorryAx"] == 0 and sandbox["gate_order"] == ["real_lean_mcp", "direct_lean", "output"], "Sandbox strict gate")
    source = args.source.read_bytes()
    require(blob(source) == SOURCE_BLOB and sha(source) == SOURCE_SHA and len(source.splitlines()) == 297, "certified source")
    require(re.findall(r"(?m)^#print axioms (\S+)\s*$", source.decode()) == NAMES, "source declaration inventory")
    run, job, pr = m["run"], m["lean_job"], m["pr"]
    require(run["id"] == 49050178798 and run["run_attempt"] == 1 and green(run), "exact independent run GREEN")
    require(run["event"] == "pull_request" and run["path"] == ".github/workflows/pr-lean-fast-check.yml" and run["head_sha"] == HEAD, "run event/path/head")
    require(run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO, "run repository")
    require(pr["number"] == 7759 and pr["head"]["sha"] == HEAD and pr["base"]["sha"] == BASE, "PR identity")
    require(pr["base"]["ref"] == "formal/real-hilbert-uniform-coercive-strong-limit" and run["head_branch"] == pr["head"]["ref"], "PR branches")
    require(pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPO, "PR repositories")
    require(pr["changed_files"] == pr["commits"] == 1 and pr["additions"] == 297 and pr["deletions"] == 0, "PR scope")
    files = m["pr_files"]
    require(len(files) == 1 and files[0]["filename"] == LEAF and files[0]["status"] == "added" and files[0]["sha"] == SOURCE_BLOB, "formal leaf source binding")
    require(files[0]["additions"] == 297 and files[0]["deletions"] == 0, "formal leaf delta")
    for key, commit, tree in (("base_commit", BASE, BASE_TREE), ("formal_commit", HEAD, TREE), ("test_merge_commit", TEST, TREE)):
        require(m[key]["sha"] == commit and m[key]["tree"]["sha"] == tree, key + " identity/tree")
    require([p["sha"] for p in m["formal_commit"]["parents"]] == [BASE], "formal parent")
    require([p["sha"] for p in m["test_merge_commit"]["parents"]] == [BASE, HEAD], "test merge parents")
    require(pr["merge_commit_sha"] == TEST, "PR test merge")
    tree = m["formal_tree"]
    require(tree["sha"] == TREE and tree["truncated"] is False, "raw formal tree")
    entries = {x["path"]: x for x in tree["tree"]}
    require(entries["MGAP4D"]["sha"] == MATH_TREE and entries["MGAP4D.lean"]["sha"] == BINDING["root_lean"], "math/root binding")
    require(all(entries[p]["sha"] == h for p,h in PIN.items()), "toolchain pins")
    gt = m["github_tree"]
    require(gt["sha"] == entries[".github"]["sha"] and gt["truncated"] is False, "github subtree")
    require({x["path"]:x["sha"] for x in gt["tree"]}["lean-cache-version"] == BINDING["cache_version"], "cache version pin")
    require(job["id"] == 150877119647 and job["run_id"] == run["id"] and job["head_sha"] == HEAD and green(job), "Lean job GREEN")
    require(job["name"] == "Changed Lean fast check" and job["runner_id"] == 1000449313 and job["runner_id"] != sandbox["runner_id"], "separate runner")
    require([j for j in m["jobs"] if j["id"] == job["id"]] == [job], "job inventory binding")
    require(all(green(j) or (j["name"] == "Relay independently certified Lean leaf outputs" and j["conclusion"] == "skipped") for j in m["jobs"]), "terminal job inventory")
    require(len([j for j in m["jobs"] if j["name"] == "Publish MCP CI completion receipt" and green(j)]) == 1, "CI completion receipt")
    for name in ("Preflight changed Lean static audit", "Run changed Lean fast check", "Upload Lean fast-check diagnostics", "Prepare independently checked added-leaf delta", "Publish certified added-leaf delta"):
        require(len([s for s in job["steps"] if s["name"] == name and green(s)]) == 1, "required step: " + name)
    with archive(args.delta, m["artifacts"]["delta"], f'lean-certified-leaf-delta-v1-{run["id"]}-1', run) as z:
        recraw = z.read("receipt.json"); rec = json.loads(recraw)
        expected = {"schema":1, "repository":REPO, "pr":7759, "run_id":run["id"], "attempt":1, "base":BASE, "head":HEAD, "test_merge":TEST, "binding":BINDING, "leaves":[LEAF], "audit":expected_axioms}
        require(all(rec.get(k) == v for k,v in expected.items()), "independent receipt identity/binding/axioms")
        rows = rec["files"]
        stem = LEAF[:-5]
        required = {"ir/" + stem + s for s in (".c", ".c.hash", ".setup.json")} | {"lib/lean/" + stem + s for s in (".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace")}
        require(len(rows) == len(required) and {r["path"] for r in rows} == required, "exact eight leaf outputs")
        require(set(z.namelist()) == {"receipt.json"} | {"delta/" + p for p in required}, "ZIP exact output set")
        for row in rows:
            raw = z.read("delta/" + row["path"])
            require(len(raw) == row["size"] and sha(raw) == row["sha256"], "leaf output bytes: " + row["path"])
        olean = next(r for r in rows if r["path"].endswith(".olean"))
    with archive(args.log, m["artifacts"]["log"], "lean-fast-check-log", run) as z:
        require(z.namelist() == ["lean-fast.log"], "exact log archive")
        lograw = z.read("lean-fast.log"); log = re.sub(r"\x1b\[[0-9;]*m", "", lograw.decode())
    module = LEAF[:-5].replace("/", ".")
    require(re.search(r"Built " + re.escape(module) + r"(?:\s|$)", log), "fresh target Lake build")
    require(re.search(r"Build completed successfully \([0-9]+ jobs\)", log), "completed Lake build")
    require(not re.search(r"(?:warning|error):\s*" + re.escape(LEAF) + r":|" + re.escape(LEAF) + r":[^\n]*:\s*(?:warning|error):", log), "target diagnostic")
    for name in NAMES:
        matches = re.findall(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
        require(len(matches) == 1 and sorted(a.strip() for a in matches[0].split(",")) == STANDARD, "exact raw axioms: " + name)
    return {"schema":"BAM_R2_INDEPENDENT_SAVED_EVIDENCE_AUDIT_V1", "status":"VERIFIED_INDEPENDENT_CI_EVIDENCE", "repository":REPO, "pr":7759, "base":BASE, "head":HEAD, "test_merge":TEST, "binding":BINDING, "run":run["id"], "job":job["id"], "runner_id":job["runner_id"], "sandbox_runner_id":sandbox["runner_id"], "separate_runner_verified":True, "sandbox_audit_sha256":sha(sandbox_raw), "source_blob":SOURCE_BLOB, "source_sha256":SOURCE_SHA, "source_lines":297, "leaf":LEAF, "delta_artifact":m["artifacts"]["delta"], "log_artifact":m["artifacts"]["log"], "delta_files_verified":len(rows), "receipt_sha256":sha(recraw), "log_sha256":sha(lograw), "olean":olean, "axioms":expected_axioms, "errors":0, "warnings":0, "sorryAx":0, "fresh_target_lake_build":True, "source_test_tree_equal":True, "independent_ci_success":True, "source_promoted":False, "memory_promoted":False}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("delta", "log", "metadata", "source", "sandbox-audit", "output"):
        p.add_argument("--" + name, required=True, type=Path)
    args = p.parse_args(); result = audit(args)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k:result[k] for k in ("status", "run", "job", "runner_id", "delta_files_verified", "errors", "warnings", "sorryAx", "receipt_sha256", "log_sha256")}, sort_keys=True))

if __name__ == "__main__":
    main()
