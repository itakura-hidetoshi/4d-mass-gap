#!/usr/bin/env python3
"""Audit saved BAM canonical publication. No network or Lean execution.

Inputs: publication ZIP, metadata {run,jobs,artifact,merged_commit,
canonical_ref,pr}, exact independent delta ZIP, and independent audit JSON.
The cached outputs inherit proof authority from the independent CI.
"""
import argparse
import hashlib
import json
import stat
import zipfile
from pathlib import Path

REPO = "itakura-hidetoshi/4d-mass-gap"
FORMAL = "formal/real-hilbert-uniform-coercive-strong-limit"
MERGED = "6e0834e6b491063290c9e63439928b30fc4c941b"
HEAD = "914f87d779e91efbaddcac0ab406227d1335084d"
BASE = "c3491fb8440ad4715a0f9ca1e3cd4ccf67fe99e4"
TEST = "de1a9e906e297bb0317f0503ba91eab13553353d"
TREE = "c7ac1645130b2607b0c8716623d4385d470be869"
DELTA_SHA = "9811c842acfb91c771d63d8db8b8b94d39986e13e1d303c1d6d556408a73ea0b"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def green(x):
    return x.get("status") == "completed" and x.get("conclusion") == "success"

def audit(args):
    m = json.loads(args.metadata.read_text())
    iraw = args.independent_audit.read_bytes(); independent = json.loads(iraw)
    require(independent["status"] == "VERIFIED_INDEPENDENT_CI_EVIDENCE" and independent["independent_ci_success"] is True, "independent audit status")
    require(independent["run"] == 49050178798 and independent["job"] == 150877119647 and independent["runner_id"] == 1000449313 and independent["sandbox_runner_id"] == 1000449310, "independent identity")
    require(independent["head"] == HEAD and independent["base"] == BASE and independent["test_merge"] == TEST and independent["binding"]["tree"] == TREE, "independent source/test binding")
    require(independent["errors"] == independent["warnings"] == independent["sorryAx"] == 0 and independent["delta_files_verified"] == 8, "independent strict audit")
    delta_raw = args.delta.read_bytes()
    require(len(delta_raw) == 573414 and sha(delta_raw) == DELTA_SHA, "exact independent delta ZIP")
    with zipfile.ZipFile(args.delta) as z:
        require(z.testzip() is None, "independent ZIP CRC")
        receipt_raw = z.read("receipt.json"); receipt = json.loads(receipt_raw)
    require(sha(receipt_raw) == independent["receipt_sha256"], "independent receipt bytes")
    require(receipt["binding"] == independent["binding"] and receipt["audit"] == independent["axioms"], "independent receipt audit/binding")
    run = m["run"]; jobs = m["jobs"]; art = m["artifact"]
    require(run["id"] == 49050944836 and green(run), "publication run GREEN")
    require(run["event"] == "push" and run["head_sha"] == MERGED and run["head_branch"] == FORMAL and run["path"] == ".github/workflows/pr-lean-fast-check.yml", "publication event/head/workflow")
    require(run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO, "publication repository")
    relay = [j for j in jobs if j["name"] == "Relay independently certified Lean leaf outputs"]
    require(len(relay) == 1 and green(relay[0]) and relay[0]["run_id"] == run["id"], "relay job GREEN")
    relay = relay[0]
    for name in ("Bind exact successful independent PR and verified leaf delta", "Verify delta and no-build imports without re-elaboration", "Publish exact merged full cache without a second Lean build", "Confirm exact merged cache is visible", "Archive relay receipt", "Publish exact merge reuse outcome"):
        require(len([s for s in relay["steps"] if s["name"] == name and green(s)]) == 1, "relay step: " + name)
    require(all(j["status"] == "completed" and j["conclusion"] in ("success", "skipped") for j in jobs), "terminal publication jobs")
    require(len([j for j in jobs if j["name"] == "Changed Lean fast check" and j["conclusion"] == "skipped"]) == 1, "confirmed no second proof build")
    require(len([j for j in jobs if j["name"] == "Publish MCP CI completion receipt" and green(j)]) == 1, "publication CI receipt")
    merged = m["merged_commit"]; canonical = m["canonical_ref"]; pr = m["pr"]
    require(merged["sha"] == MERGED and merged["tree"]["sha"] == TREE and [p["sha"] for p in merged["parents"]] == [BASE, HEAD], "exact two-parent merged source/test tree")
    require(canonical["ref"] == "refs/heads/" + FORMAL and canonical["object"]["sha"] == MERGED and canonical["object"]["type"] == "commit", "observed canonical ref")
    require(pr["number"] == 7759 and pr["merged"] is True and pr["state"] == "closed" and pr["merge_commit_sha"] == MERGED, "merged formal PR")
    require(pr["head"]["sha"] == HEAD and pr["base"]["sha"] == BASE and pr["base"]["ref"] == FORMAL, "PR parents/branch")
    raw = args.publication.read_bytes()
    require(art["name"] == "lean-certified-merge-relay-v1-receipt" and art["expired"] is False, "publication artifact identity")
    require(0 < len(raw) <= 1048576 and len(raw) == art["size_in_bytes"] and "sha256:" + sha(raw) == art["digest"], "publication ZIP bytes/digest")
    origin = art["workflow_run"]
    require(origin["id"] == run["id"] and origin["head_sha"] == MERGED and origin["repository_id"] == origin["head_repository_id"] == run["repository"]["id"], "publication artifact provenance")
    with zipfile.ZipFile(args.publication) as z:
        require(z.testzip() is None and len(z.namelist()) == 2 and set(z.namelist()) == {"verified-receipt.json", "published-receipt.json"}, "publication ZIP CRC/file set")
        require(all(not stat.S_ISLNK(i.external_attr >> 16) for i in z.infolist()), "publication ZIP symlink")
        verified_raw = z.read("verified-receipt.json"); published_raw = z.read("published-receipt.json")
        verified = json.loads(verified_raw); published = json.loads(published_raw)
    extensions = {"merged_commit":MERGED, "independent_job_id":150877119647, "cache_base":BASE, "cache_proof_run":49041682855, "artifact_id":16649575914, "artifact_digest":"sha256:" + DELTA_SHA}
    require(verified == {**receipt, **extensions}, "verified receipt exact inheritance and extension")
    require(published == {**verified, "cache_validation":"exact_no_build_imports_success"}, "published receipt exact inheritance/import success")
    return {"schema":"BAM_CANONICAL_PUBLICATION_SAVED_EVIDENCE_AUDIT_V1", "status":"VERIFIED_MERGED_AND_PUBLISHED", "repository":REPO, "pr":7759, "canonical":MERGED, "head":HEAD, "base":BASE, "test_merge":TEST, "binding":receipt["binding"], "source_test_merged_tree_equal":True, "publication_run":run["id"], "publication_job":relay["id"], "publication_runner_id":relay.get("runner_id"), "publication_artifact":art, "verified_receipt_sha256":sha(verified_raw), "published_receipt_sha256":sha(published_raw), "independent_audit_sha256":sha(iraw), "independent_run":49050178798, "independent_job":150877119647, "independent_artifact":16649575914, "independent_digest":"sha256:" + DELTA_SHA, "cache_base":BASE, "cache_proof_run":49041682855, "cache_validation":"exact_no_build_imports_success", "new_lean_build":False, "axioms":receipt["audit"], "leaf_outputs":receipt["files"], "source_blob":independent["source_blob"], "source_sha256":independent["source_sha256"], "errors":0, "warnings":0, "sorryAx":0, "diagnostic_scope":"independently certified BAM leaf", "publication_run_updated_at":run["updated_at"]}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("publication", "metadata", "delta", "independent-audit", "output"):
        parser.add_argument("--" + key, required=True, type=Path)
    args = parser.parse_args(); result = audit(args)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k:result[k] for k in ("status", "canonical", "publication_run", "publication_job", "verified_receipt_sha256", "published_receipt_sha256")}, sort_keys=True))

if __name__ == "__main__":
    main()
