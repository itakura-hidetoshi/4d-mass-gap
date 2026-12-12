#!/usr/bin/env python3
"""Recheck actual BAI R1 failure bytes and bind only the diagnosed proof repairs.

This is a failure replay, not Lean certification of the replacement candidate.
The BAH parent auditor must run first and recreate its 39 historical receipts.
"""
import hashlib
import io
import json
import os
import re
import urllib.error
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

STANDARD = {"Classical.choice", "Quot.sound", "propext"}
PREFIX = "MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_"
FAILED = {PREFIX + "law_mean_difference", PREFIX + "refresh_difference_bound"}
EXPECTED_DIAGNOSTICS = sorted([
    (47, 3, "warning"), (82, 11, "warning"), (82, 11, "warning"),
    (148, 7, "warning"), (148, 7, "warning"),
    (199, 11, "error"), (249, 46, "error"),
])


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def contract(text):
    """Keep all statements, imports, options and non-proof scaffolding exact."""
    starts = list(re.finditer(r"(?m)^(def|theorem) (p4Q2PZ37BAI_\w+)\b", text))
    assert len(starts) == 10 and len({m[2] for m in starts}) == 10
    all_starts = list(re.finditer(r"(?m)^(?:def|theorem)\s+\w+", text))
    assert [m.start() for m in starts] == [m.start() for m in all_starts]
    rows = []
    for i, m in enumerate(starts):
        block = text[m.start():starts[i + 1].start() if i + 1 < len(starts) else len(text)]
        assert m[1] == "theorem"
        parts = re.split(r"\s*:=", block, maxsplit=1)
        assert len(parts) == 2
        header, body = parts
        rows.append((m[2], header, tuple(line for line in body.splitlines()[1:]
                                       if line and not line[0].isspace())))
    return (text[:starts[0].start()], tuple(rows),
            tuple(re.findall(r"(?m)^import .+$", text)),
            tuple(re.findall(r"(?m)^#print axioms (\S+)\s*$", text)))


def j(z, name):
    return json.loads(z.read(name))


def check_zip(z):
    names = z.namelist()
    assert len(names) == len(set(names))
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts
               and not n.endswith("/") for n in names)
    assert z.testzip() is None


def verify_archives(full, compact, pack, out):
    """Verify contents after the caller has verified both exact archive digests."""
    pin = pack["codeai_repair"]["bai_r1_failure"]
    check_zip(full)
    check_zip(compact)
    assert sha(compact.read("full-evidence-index.json")) == pin["index_sha256"]
    index = j(compact, "full-evidence-index.json")
    assert len(index) == pin["full_files"] == 55
    assert len({x["path"] for x in index}) == 55
    assert set(full.namelist()) == {x["path"] for x in index}
    assert set(compact.namelist()) == set(full.namelist()) | {"full-evidence-index.json"}
    for row in index:
        raw = full.read(row["path"])
        assert row["included"] is True and len(raw) == row["bytes"]
        assert sha(raw) == row["sha256"] and compact.read(row["path"]) == raw
    assert full.read("fixed-head.txt").decode().strip() == pin["head"]
    fixed_pack = full.read("fixed-pack.json")
    assert sha(fixed_pack) == pin["historical_pack_sha256"]
    assert blob(fixed_pack) == pin["historical_pack_blob"]
    oldpack = json.loads(fixed_pack)
    assert oldpack["baseline_commit"] == pack["baseline_commit"]
    assert oldpack["baseline_mgap4d_tree"] == pack["baseline_mgap4d_tree"]
    for key in ("parent_sandbox", "baseline_ci", "baseline_tree"):
        assert oldpack["codeai_repair"][key] == pack["codeai_repair"][key]
    for name, digest in pin["pinned_files"].items():
        assert sha(full.read(name)) == digest
    failed_source = full.read("BAI/BAIR1A0/Candidate.lean")
    assert blob(failed_source) == pin["source_blob"]
    assert sha(failed_source) == pin["source_sha256"]
    assert len(failed_source.splitlines()) == pin["source_lines"] == 263
    assert oldpack["groups"][0]["candidates"][0]["blob"] == pin["source_blob"]
    declarations = oldpack["groups"][0]["declarations"]
    assert declarations == pack["groups"][0]["declarations"] and len(declarations) == 10
    assert re.findall(r"(?m)^#print axioms (\S+)\s*$", failed_source.decode()) == declarations
    coverage = j(full, "BAI/BAIR1A0/full-source-evaluation.json")
    assert coverage["origin"] == "real_lean_mcp" and coverage["proof_authority"] is False
    assert coverage["complete"] is True and coverage["terminal"] is True
    assert coverage["partial"] is False and coverage["still_elaborating_lines"] is None
    assert coverage["source_sha256"] == sha(failed_source)
    assert coverage["observed_scope"] == [1, 263] and coverage["source_lines"] == 263
    assert coverage["expected_declarations"] == coverage["accounted_declarations"] == 10
    assert coverage["last_audit_line"] == 263
    raw_result = j(full, "BAI/BAIR1A0/mcp-observation-1.json")["result"]
    assert raw_result["isError"] is False and len(raw_result["content"]) == 1
    raw_observation = raw_result["structuredContent"]["result"]
    assert json.loads(raw_result["content"][0]["text"]) == raw_observation
    assert raw_observation["success"] is False and raw_observation["partial"] is False
    assert raw_observation["timed_out"] is False
    assert raw_observation["still_elaborating_lines"] is None
    assert raw_observation["failed_dependencies"] == []
    raw_axioms = {}
    raw_audit_lines = {}
    diagnostics = []
    for item in raw_observation["items"]:
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]", item["message"], re.S)
        if match:
            assert item["severity"] == "info" and match[1] not in raw_axioms
            raw_axioms[match[1]] = sorted(x.strip() for x in match[2].split(","))
            raw_audit_lines[match[1]] = item["line"]
        elif item["severity"] in ("error", "warning"):
            diagnostics.append({**item, "origin": "real_lean_mcp"})
        else:
            raise AssertionError("unexpected raw MCP observation item")
    assert diagnostics == coverage["all_diagnostics"]
    assert sorted((d["line"], d["column"], d["severity"]) for d in diagnostics) == EXPECTED_DIAGNOSTICS
    assert len(raw_axioms) == 10 and set(raw_axioms) == set(declarations)
    assert [row["name"] for row in coverage["rows"]] == declarations
    for row in coverage["rows"]:
        name = row["name"]
        assert row["axioms"] == raw_axioms[name] and row["audit_line"] == raw_audit_lines[name]
        expected = [d for d in diagnostics if row["declaration_line"] <= d["line"] <= row["end_line"]]
        assert row["diagnostics"] == expected
        if name in FAILED:
            assert row["status"] == "AXIOM_OBSTRUCTION"
            assert set(row["axioms"]) == STANDARD | {"sorryAx"}
            assert len(expected) == 1 and expected[0]["severity"] == "error"
        else:
            assert set(row["axioms"]) == STANDARD
            assert all(d["severity"] == "warning" for d in expected)
            assert row["status"] == ("DIAGNOSTIC_PRESENT" if expected else "AXIOM_OBSERVED_STANDARD_ONLY")
    protected = {n: v for n, v in raw_axioms.items() if n not in FAILED}
    saved = j(full, "observed-axiom-preservation.json")
    assert saved["candidate"] == "BAIR1A0" and saved["source_sha256"] == sha(failed_source)
    assert saved["axioms"] == protected == pin["protected_axioms"] and len(protected) == 8
    plan = j(full, "internal-repair/BAIR1A0/whole-source-repair-plan.json")
    assert plan["source_sha256"] == sha(failed_source) and plan["scope"] == [1, 263]
    assert plan["rows"] == coverage["rows"] and plan["all_diagnostics"] == diagnostics
    assert plan["protected_axioms"] == protected
    assert plan["repair_order"] == "all rows classified before any generation"
    assert plan["source_contract_preserved"] is True
    for row in coverage["rows"]:
        expected = "direct" if row["name"] in FAILED else "warning" if row["diagnostics"] else "clean"
        assert plan["classifications"][row["name"]] == expected
    receipt = j(full, "BAI/BAIR1A0/receipt.json")
    assert receipt["candidate"] == "BAIR1A0" and receipt["source_head"] == pin["head"]
    assert receipt["sha256"] == sha(failed_source) and receipt["blob"] == blob(failed_source)
    assert receipt["full_source_evaluation"] == coverage and receipt["mcp_diagnostics"] == diagnostics
    assert receipt["failure_stage"] == "real_lean_mcp" and receipt["mcp_gate"] == "HOLD"
    assert receipt["status"] == "MCP_OBSTRUCTION" and receipt["gate_order"] == ["real_lean_mcp"]
    assert receipt["mcp_called"] is True and receipt["direct_called"] is False
    assert receipt["direct_seconds"] == 0 and receipt["exit_code"] is None
    assert all(receipt[k] is False for k in ("independent_ci_success", "source_promoted", "memory_promoted"))
    assert not any(n.startswith("GREEN/") or "/direct-" in n for n in full.namelist())
    summary = j(full, "summary.json")
    assert summary["head"] == pin["head"] and summary["baseline_commit"] == pack["baseline_commit"]
    assert summary["mcp_calls"] == summary["mcp_client_starts"] == 1 and summary["winners"] == {}
    assert all(summary[k] is False for k in ("independent_ci_success", "source_promoted", "memory_promoted"))
    historical = pin["historical_receipts"]
    assert len(historical) == 39
    assert set(historical) == {n for n in full.namelist() if n.endswith("-replay.json")}
    assert {**pack["codeai_repair"]["parent_sandbox"]["historical_receipts"],
            "bah-parent-replay.json": historical["bah-parent-replay.json"]} == historical
    for name, digest in historical.items():
        actual = (out / name).read_bytes()
        assert sha(actual) == digest and actual == full.read(name), name
    repairs = pin["repairs"]
    assert len(repairs) == 5
    assert sorted(d for item in repairs for d in item["diagnostic_lines"]) == [47, 82, 148, 199, 249]
    oldtext = failed_source.decode()
    repaired = oldtext
    for item in repairs:
        old, new = item["old"], item["new"]
        assert old != new and oldtext.count(old) == 1 and repaired.count(old) == 1
        first = oldtext[:oldtext.index(old)].count("\n") + 1
        last = first + len(old.rstrip("\n").splitlines()) - 1
        owners = [row for row in coverage["rows"]
                  if row["declaration_line"] <= first <= last <= row["end_line"]]
        assert len(owners) == 1 and item["reason"]
        owner = owners[0]
        assert all(owner["declaration_line"] <= line <= owner["end_line"]
                   for line in item["diagnostic_lines"])
        repaired = repaired.replace(old, new, 1)
    new_source = repaired.encode()
    assert contract(oldtext) == contract(repaired)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|debug\.skipKernelTC|set_option\s+linter\.", repaired)
    entry = pack["groups"][0]["candidates"][0]
    assert Path(entry["path"]).read_bytes() == new_source
    assert blob(new_source) == pin["repaired_source_blob"] == entry["blob"]
    assert sha(new_source) == pin["repaired_source_sha256"]
    assert len(new_source.splitlines()) == pin["repaired_source_lines"]
    result = {
        "schema": "BAI_R1_FAILURE_REPLAY_V1", "head": pin["head"],
        "failed_run": pin["run"], "failed_job": pin["job"],
        "canonical": pack["baseline_commit"], "full_digest": pin["full_original"]["digest"],
        "compact_digest": pin["digest"], "full_index_verified": 55, "compact_files_verified": 55,
        "source_sha256": sha(failed_source), "source_blob": blob(failed_source),
        "source_lines": 263, "complete_terminal_real_mcp": True,
        "declarations": 10, "errors": 2, "warnings": 5,
        "protected_axioms": protected, "failed_axiom_obstructions": sorted(FAILED),
        "failed_sorryAx_rows": 2, "failed_candidate_promoted": False, "direct_lean_called": False,
        "historical_receipts": historical, "historical_actual_archives_rechecked": True,
        "repaired_source_blob": blob(new_source), "new_source_sha256": sha(new_source),
        "repaired_source_lines": len(new_source.splitlines()), "proof_only_repairs": len(repairs),
        "theorem_contract_preserved": True, "current_candidate_lean_certified": False,
    }
    target = out / "bai-r1-failure-replay.json"
    raw = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if target.exists():
        assert target.read_bytes() == raw
    else:
        target.write_bytes(raw)
    return result


def main():
    pack = json.loads(Path(os.environ["PACK"]).read_text())
    pin = pack["codeai_repair"]["bai_r1_failure"]
    root = os.environ["GITHUB_API_URL"] + "/repos/" + os.environ["GITHUB_REPOSITORY"]
    headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
               "Accept": "application/vnd.github+json"}

    def read(path):
        with urllib.request.urlopen(urllib.request.Request(root + path, headers=headers), timeout=30) as res:
            return json.load(res)

    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, response_headers, newurl):
            return None

    def archive(apin):
        metadata = read("/actions/artifacts/" + str(apin["artifact"]))
        assert not metadata["expired"] and metadata["size_in_bytes"] == apin["bytes"]
        assert metadata["digest"] == "sha256:" + apin["digest"]
        assert metadata["workflow_run"]["id"] == pin["run"]
        assert metadata["workflow_run"]["head_sha"] == pin["head"]
        request = urllib.request.Request(root + "/actions/artifacts/" + str(apin["artifact"]) + "/zip", headers=headers)
        try:
            urllib.request.build_opener(NoRedirect()).open(request, timeout=30)
            raise AssertionError("expected GitHub archive redirect")
        except urllib.error.HTTPError as exc:
            assert exc.code in (301, 302, 303, 307, 308)
            location = exc.headers["Location"]
        assert location.startswith("https://")
        with urllib.request.urlopen(location, timeout=60) as response:
            raw = response.read(apin["bytes"] + 1)
        assert len(raw) == apin["bytes"] and sha(raw) == apin["digest"]
        return zipfile.ZipFile(io.BytesIO(raw))

    run = read("/actions/runs/" + str(pin["run"]))
    assert run["head_sha"] == pin["head"] and run["status"] == "completed" and run["conclusion"] == "failure"
    job = read("/actions/jobs/" + str(pin["job"]))
    assert job["run_id"] == pin["run"] and job["status"] == "completed" and job["conclusion"] == "failure"
    failures = [s["name"] for s in job["steps"] if s["conclusion"] == "failure"]
    assert failures == ["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]
    required = ["Re-evaluate exact BAH parent, all 38 historical receipts and actual R1 failure",
                "Verify exact full cache and no-build requested imports",
                "Check exact restored BAH independently certified module",
                "Preserve all candidate and cache evidence", "Preserve compact current audit companion"]
    for name in required:
        steps = [s for s in job["steps"] if s["name"] == name]
        assert len(steps) == 1 and steps[0]["conclusion"] == "success"
    out = Path(os.environ["RUNNER_TEMP"]) / "warm-evidence"
    assert out.is_dir()
    with archive(pin["full_original"]) as full, archive(pin) as compact:
        result = verify_archives(full, compact, pack, out)
    print("BAI_R1_ACTUAL_FAILURE_REPLAY_SUCCESS " + json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
