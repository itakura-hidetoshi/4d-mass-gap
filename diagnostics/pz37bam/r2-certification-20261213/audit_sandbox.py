#!/usr/bin/env python3
"""Audit the saved BAM R2 Sandbox evidence, without network or Lean execution.

Metadata JSON: {"run": <raw GitHub run>, "job": <raw warm Sandbox job>,
                "artifacts": [<raw full artifact>, <raw compact artifact>]}.
This verifies the archived Sandbox evidence; it is not independent Lean CI.
"""
import argparse
import hashlib
import json
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath

REPOSITORY = "itakura-hidetoshi/4d-mass-gap"
HEAD = "9c3179c8e9cfdfabd0befd7abd00d0c569bb7728"
BASELINE = "c3491fb8440ad4715a0f9ca1e3cd4ccf67fe99e4"
BASELINE_TREE = "c27c1774dfbdd497dd404bab9ef5858045c99c06"
RUN = 49049106641
JOB = 150873662880
RUNNER = 1000449310
SOURCE_BLOB = "19c3b6e7e27fdf21538d13c558ce738d34f823bc"
SOURCE_SHA256 = "93876da7f170e829f6b8f7f923fb156297ce4f1c82166e265143703f1886dc8f"
PACK_BLOB = "9abc8092203cd077e0fdc53936399b0360ff3664"
PACK_SHA256 = "5d45961f0a8777d87b590958a691a70b9dd0d729f779d6b2d7b90355c6e43bae"
FAILURE_REPLAY_SHA256 = "dfba52afb4082859e7a8319ebbeddc38ab348e35c22513edebfc7b032c275bc8"
PREFIX = "BAM/BAMR2A0/"
STANDARD = ["Classical.choice", "Quot.sound", "propext"]
DECLARATIONS = ["MGAP4D.MathlibAnalytic.p4Q2PZ37BAM_" + n for n in
                ("mean_cont", "mean_lower", "entropy_average", "two_refresh_entropy")]
SOURCE_LINES = 297


class AuditError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise AuditError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def read_json(archive, name):
    return json.loads(archive.read(name))


def axiom_map(text):
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    require(len(rows) == 4 and len({n for n, _ in rows}) == 4, "four unique raw axiom prints required")
    result = {n: sorted(a.strip() for a in values.split(",") if a.strip()) for n, values in rows}
    require(set(result) == set(DECLARATIONS), "raw axiom declaration inventory differs")
    require(all(a == STANDARD for a in result.values()), "nonstandard or duplicate raw axiom dependency")
    return result


def archive_metadata(meta, name, path):
    entries = [a for a in meta["artifacts"] if a["name"] == name]
    require(len(entries) == 1, "artifact metadata missing or duplicated: " + name)
    a = entries[0]
    require(a["expired"] is False, "artifact is expired: " + name)
    require(type(a["id"]) is int and a["id"] > 0, "invalid artifact ID")
    require(a["workflow_run"]["id"] == RUN and a["workflow_run"]["head_sha"] == HEAD,
            "artifact run/head binding differs")
    raw = Path(path).read_bytes()
    require(len(raw) == a["size_in_bytes"] and "sha256:" + sha(raw) == a["digest"],
            "archive size/SHA-256 differs: " + name)
    return {"id": a["id"], "name": name, "bytes": len(raw), "sha256": sha(raw)}


def verify_archive(archive):
    names = archive.namelist()
    require(len(names) == len(set(names)), "duplicate ZIP member")
    require(all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts
                and not n.endswith("/") for n in names), "non-file or unsafe ZIP member")
    require(archive.testzip() is None, "ZIP CRC mismatch")


def verify_metadata(meta):
    run, job = meta["run"], meta["job"]
    require(run["id"] == RUN and run["head_sha"] == HEAD, "run/head differs")
    require(run["status"] == "completed" and run["conclusion"] == "success", "Sandbox run is not successful")
    require(job["id"] == JOB and job["run_id"] == RUN and job["runner_id"] == RUNNER,
            "Sandbox job/runner differs")
    require(job["status"] == "completed" and job["conclusion"] == "success", "Sandbox job is not successful")
    require(all(s["status"] == "completed" and s["conclusion"] in ("success", "skipped")
                for s in job["steps"]), "unfinished or failed Sandbox step")
    required_steps = (
        "Bind pack and source pins",
        "Re-evaluate BAL parent and all historical failure and certification evidence",
        "Restore Lean once", "Restore mathlib once", "Restore exact certified full project",
        "Verify exact full cache and no-build requested imports",
        "Check exact restored BAL independently certified module",
        "Evaluate full source before any CodeAI repair; MCP first and direct Lean second",
        "Preserve all candidate and cache evidence", "Preserve compact current audit companion",
    )
    for name in required_steps:
        rows = [s for s in job["steps"] if s["name"] == name]
        require(len(rows) == 1 and rows[0]["conclusion"] == "success", "required step unsuccessful: " + name)


def verify_coverage(cov, origin, source):
    require(cov["origin"] == origin and cov["proof_authority"] is False, "coverage origin/authority differs")
    require(cov["complete"] is True and cov["terminal"] is True, "coverage is incomplete or nonterminal")
    if origin == "real_lean_mcp":
        require(cov["partial"] is False and cov["still_elaborating_lines"] in (None, []), "MCP coverage is partial")
    require(cov["source_sha256"] == sha(source) and cov["source_lines"] == SOURCE_LINES
            and cov["last_audit_line"] == SOURCE_LINES and cov["observed_scope"] == [1, SOURCE_LINES],
            "coverage source/range differs")
    require(cov["expected_declarations"] == cov["accounted_declarations"] == 4, "coverage declaration count differs")
    require(cov["all_diagnostics"] == [], "coverage contains diagnostics")
    require([r["name"] for r in cov["rows"]] == DECLARATIONS, "coverage declaration order differs")
    expected_positions = [(39, 46, 294), (47, 55, 295), (56, 104, 296), (105, 293, 297)]
    for row, expected in zip(cov["rows"], expected_positions, strict=True):
        require(row["status"] == "AXIOM_OBSERVED_STANDARD_ONLY" and row["diagnostics"] == []
                and row["axioms"] == STANDARD, "coverage contains nonstandard axiom/diagnostic/status")
        require((row["declaration_line"], row["end_line"], row["audit_line"]) == expected,
                "coverage declaration/audit positions differ")
    return {r["name"]: r["axioms"] for r in cov["rows"]}


def audit(full_path, compact_path, metadata, source_path):
    verify_metadata(metadata)
    full_meta = archive_metadata(metadata, "warm-lean-reusable-evidence", full_path)
    compact_meta = archive_metadata(metadata, "bam-r2-compact-audit-evidence", compact_path)
    source = Path(source_path).read_bytes()
    require(blob(source) == SOURCE_BLOB and sha(source) == SOURCE_SHA256, "local fixed source differs")
    require(len(source.decode().splitlines()) == SOURCE_LINES, "local source line count differs")
    require(re.findall(r"(?m)^#print axioms (\S+)\s*$", source.decode()) == DECLARATIONS,
            "local source axiom print inventory differs")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.",
                          source.decode()), "forbidden source construct")
    with zipfile.ZipFile(full_path) as full, zipfile.ZipFile(compact_path) as compact:
        verify_archive(full)
        verify_archive(compact)
        index_raw = compact.read("full-evidence-index.json")
        index = json.loads(index_raw)
        require(len(index) == len({r["path"] for r in index}), "duplicate indexed path")
        require({r["path"] for r in index} == set(full.namelist()), "full archive/index path set differs")
        included = {r["path"] for r in index if r["included"] is True}
        require(set(compact.namelist()) == included | {"full-evidence-index.json"}, "compact archive/index path set differs")
        nested_archives = 0
        for row in index:
            raw = full.read(row["path"])
            require(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "indexed bytes differ: " + row["path"])
            require(type(row["included"]) is bool, "non-boolean index inclusion")
            if row["included"]:
                require(compact.read(row["path"]) == raw, "full/compact bytes differ: " + row["path"])
            else:
                require(row["path"].endswith(".zip"), "compact excluded a non-archive file")
                import io
                with zipfile.ZipFile(io.BytesIO(raw)) as nested:
                    verify_archive(nested)
                nested_archives += 1
        require(full.read("fixed-head.txt").decode().strip() == HEAD, "fixed head differs")
        pack_raw = full.read("fixed-pack.json")
        require(sha(pack_raw) == PACK_SHA256 and blob(pack_raw) == PACK_BLOB, "fixed pack differs")
        pack = json.loads(pack_raw)
        cfg = pack["codeai_repair"]
        require(pack["baseline_commit"] == BASELINE and cfg["baseline_tree"] == BASELINE_TREE, "baseline differs")
        require(pack["groups"][0]["id"] == "BAM" and pack["groups"][0]["declarations"] == DECLARATIONS,
                "pack group inventory differs")
        require(len(pack["groups"]) == 1 and len(pack["groups"][0]["candidates"]) == 1,
                "pack has extra groups or candidates")
        require(pack["groups"][0]["candidates"][0]["blob"] == SOURCE_BLOB, "pack candidate differs")
        require(full.read(PREFIX + "Candidate.lean") == full.read("GREEN/BAM.lean") == source,
                "candidate/GREEN/local source bytes differ")
        require("internal-obstruction.json" not in full.namelist(), "successful attempt retains current obstruction")
        candidate = read_json(full, PREFIX + "receipt.json")
        green = read_json(full, "GREEN/receipt.json")
        require(candidate["gate_order"] == ["real_lean_mcp", "direct_lean"], "candidate gate order differs")
        require(green["gate_order"] == ["real_lean_mcp", "direct_lean", "output"], "GREEN gate order differs")
        require({k: v for k, v in candidate.items() if k != "gate_order"}
                == {k: v for k, v in green.items() if k != "gate_order"}, "candidate/GREEN receipts differ")
        mcp_cov = read_json(full, PREFIX + "full-source-evaluation.json")
        direct_cov = read_json(full, PREFIX + "direct-full-source-evaluation.json")
        ax = verify_coverage(mcp_cov, "real_lean_mcp", source)
        require(verify_coverage(direct_cov, "direct_lean", source) == ax, "MCP/direct axiom inventory differs")
        for rec in (candidate, green):
            require(rec["candidate"] == "BAMR2A0" and rec["group"] == "BAM" and rec["source_head"] == HEAD,
                    "receipt source identity differs")
            require(rec["sha256"] == SOURCE_SHA256 and rec["blob"] == SOURCE_BLOB, "receipt source digest differs")
            require(rec["mcp_gate"] == rec["direct_gate"] == "SUCCESS"
                    and rec["status"] == "DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY", "receipt is not successful")
            require(rec["complete"] is True and type(rec["exit_code"]) is int and rec["exit_code"] == 0
                    and rec["mcp_called"] is True and rec["direct_called"] is True, "execution receipt incomplete")
            require(rec["mcp_diagnostics"] == rec["direct_diagnostics"] == [], "receipt contains diagnostics")
            require(rec["full_source_evaluation"] == mcp_cov and rec["direct_full_source_evaluation"] == direct_cov,
                    "receipt/stored coverage differs")
            expected_audit = {"audited_declarations": DECLARATIONS, "axioms": ax,
                              "warning_count": 0, "error_count": 0, "sorryAx": False}
            require(rec["mcp_audit"] == rec["direct_audit"] == expected_audit,
                    "receipt MCP/direct audit schema or contents differ")
            require(all(rec[k] is False for k in ("independent_ci_success", "source_promoted", "memory_promoted")),
                    "Sandbox receipt overstates promotion")
            require(rec["mcp_observation"] == {"success": True, "partial": False, "errors": [],
                                              "source_sha256": SOURCE_SHA256}, "semantic MCP observation differs")
        observation_names = [n for n in full.namelist() if re.fullmatch(re.escape(PREFIX) + r"mcp-observation-\d+\.json", n)]
        observation_names.sort(key=lambda n: int(re.search(r"(\d+)\.json$", n)[1]))
        require(observation_names and len(observation_names) <= cfg["max_same_source_observations"], "MCP observation count invalid")
        require([int(re.search(r"(\d+)\.json$", n)[1]) for n in observation_names]
                == list(range(1, len(observation_names) + 1)), "MCP observations are not consecutive")
        for position, name in enumerate(observation_names):
            outer = read_json(full, name)["result"]
            body = outer["structuredContent"]["result"]
            require(outer["isError"] is False and len(outer["content"]) == 1
                    and json.loads(outer["content"][0]["text"]) == body, "raw MCP representation mismatch")
            if position < len(observation_names) - 1:
                require(body["partial"] is True, "re-observation occurred after terminal MCP response")
                continue
            require(body["success"] is True and body["partial"] is False and body["timed_out"] is False
                    and body["still_elaborating_lines"] in (None, []) and body["failed_dependencies"] == [], "raw MCP is not complete success")
            require(all(item["severity"] in ("info", "hint") for item in body["items"]),
                    "raw MCP has error/warning diagnostics")
            require(axiom_map("\n".join(item["message"] for item in body["items"])) == ax, "raw MCP axioms differ")
        direct_raw = full.read(PREFIX + "direct.log")
        require(sha(direct_raw) == green["direct_log_sha256"], "direct log SHA-256 differs")
        require(axiom_map(direct_raw.decode()) == ax, "direct raw axiom map differs")
        require(not re.search(r"(?:warning|error):|sorryAx", direct_raw.decode()), "direct log contains error/warning/sorryAx")
        olean = full.read(PREFIX + "Candidate.olean")
        require(len(olean) > 0, "compiled candidate olean is empty")
        summary = read_json(full, "summary.json")
        require(summary["head"] == HEAD and summary["baseline_commit"] == BASELINE
                and summary["baseline_tree_preserved"] is True, "summary baseline binding differs")
        require(summary["records"] == [green] and summary["winners"] == {"BAM": SOURCE_SHA256}, "summary winner/receipt differs")
        require(summary["mcp_calls"] == len(observation_names) and summary["mcp_client_starts"] == 1,
                "summary MCP accounting differs")
        require(all(summary[k] is False for k in ("independent_ci_success", "source_promoted", "memory_promoted")),
                "summary overstates promotion")
        runtime = read_json(full, "baseline-cache-receipt.json")["runtime"]
        ci, pub = cfg["baseline_ci"], cfg["parent_sandbox"]["publication"]
        expected_runtime = {k: ci[k] for k in ("run_id", "head_sha", "job_id", "conclusion", "publication")}
        expected_runtime.update({"artifact_id": pub["artifact"], "artifact_bytes": pub["bytes"],
            "artifact_digest": "sha256:" + pub["digest"], "published_receipt_sha256": pub["published_sha256"],
            "verified_receipt_sha256": pub["verified_sha256"]})
        require(runtime == expected_runtime, "exact published BAL runtime cache receipt differs")
        require(not re.search(r"(?:warning|error):|sorryAx", full.read("imports.log").decode()), "import probe contains diagnostics")
        hist = cfg["bam_r1_failure"]["historical_receipts"]
        require(len(hist) == 46, "ancestor receipt count differs")
        require({k: v for k, v in hist.items() if k != "bal-parent-replay.json"}
                == cfg["parent_sandbox"]["historical_receipts"], "ancestor receipt maps differ")
        for name, digest in hist.items():
            require(sha(full.read(name)) == digest, "ancestor replay receipt SHA-256 differs: " + name)
        replay_names = {n for n in full.namelist() if n.endswith("-replay.json")}
        require(replay_names == set(hist) | {"bam-r1-failure-replay.json"}, "unexpected or missing replay receipts")
        failure_raw = full.read("bam-r1-failure-replay.json")
        require(sha(failure_raw) == FAILURE_REPLAY_SHA256, "R1 exact failure replay receipt differs")
        failure = json.loads(failure_raw)
        require(failure["historical_receipts"] == hist and failure["historical_actual_archives_rechecked"] is True,
                "R1 replay ancestry differs")
        require(failure["complete_terminal_real_mcp"] is True and failure["theorem_contract_preserved"] is True
                and failure["errors"] == 1 and failure["warnings"] == 0 and failure["proof_only_repairs"] == 1,
                "R1 exact failure/repair classification differs")
        require(all(ax[n] == a for n, a in failure["protected_axioms"].items()) and len(failure["protected_axioms"]) == 3,
                "previously observed standard axioms changed")
        parent = read_json(full, "bal-parent-replay.json")
        require(parent["canonical"] == BASELINE and parent["historical_actual_archives_rechecked"] is True
                and parent["historical_receipts"] == cfg["parent_sandbox"]["historical_receipts"], "parent replay binding differs")
        return {"schema": "BAM_R2_SAVED_EVIDENCE_AUDIT_V1", "status": "VERIFIED_SANDBOX_EVIDENCE",
            "repository": REPOSITORY, "head": HEAD, "baseline_commit": BASELINE, "run": RUN, "job": JOB,
            "runner_id": RUNNER, "full_artifact": full_meta, "compact_artifact": compact_meta,
            "full_files_verified": len(index), "compact_files_verified": len(included) + 1,
            "nested_zip_crc_verified": nested_archives, "index_sha256": sha(index_raw),
            "source_blob": SOURCE_BLOB, "source_sha256": SOURCE_SHA256, "source_lines": SOURCE_LINES,
            "candidate_green_source_bytes_equal": True, "pack_blob": PACK_BLOB, "pack_sha256": PACK_SHA256,
            "declarations": 4, "axioms": ax, "errors": 0, "warnings": 0, "sorryAx": 0,
            "mcp_complete_terminal": True, "direct_complete_terminal": True,
            "gate_order": green["gate_order"], "mcp_calls": len(observation_names),
            "mcp_seconds": green["mcp_seconds"], "direct_seconds": green["direct_seconds"],
            "candidate_olean_bytes": len(olean), "candidate_olean_sha256": sha(olean),
            "direct_log_sha256": sha(direct_raw), "green_receipt_sha256": sha(full.read("GREEN/receipt.json")),
            "candidate_receipt_sha256": sha(full.read(PREFIX + "receipt.json")),
            "historical_replay_receipts_byte_verified": len(hist), "r1_failure_replay_sha256": sha(failure_raw),
            "historical_archives_reexecuted_in_this_audit": False, "exact_runtime_baseline_verified": True,
            "independent_ci_success": False, "source_promoted": False, "memory_promoted": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("full", "compact", "metadata", "source", "output"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    try:
        report = audit(args.full, args.compact, json.loads(Path(args.metadata).read_text()), args.source)
        raw = (json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()
        target = Path(args.output)
        if target.exists():
            require(target.read_bytes() == raw, "refusing to overwrite differing audit output")
        else:
            target.write_bytes(raw)
        print(raw.decode(), end="")
    except (AuditError, KeyError, OSError, ValueError, zipfile.BadZipFile) as exc:
        print(json.dumps({"schema": "BAM_R2_SAVED_EVIDENCE_AUDIT_V1", "status": "AUDIT_OBSTRUCTION",
                          "error": type(exc).__name__ + ": " + str(exc)}, ensure_ascii=False), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
