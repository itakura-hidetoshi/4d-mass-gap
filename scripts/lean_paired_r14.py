"""Two fresh R14 evaluations; only certify after both immutable archives pass."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

STANDARD = ["Classical.choice", "Quot.sound", "propext"]
VERSIONS = {"lean-lsp-mcp": "0.30.0", "leanclient": "0.13.2", "mcp": "2.0.0"}
LANES = ("sandbox", "independent")
GATES = ["real_lean_mcp", "direct_lean", "output"]


def require(test, msg):
    if not test:
        raise ValueError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def load(root, path):
    require(re.fullmatch(r"diagnostics/pz37[a-z0-9]+/path-r[0-9]+-v1/pack-r[0-9]+\.json", path), "pack path")
    raw = (root / path).read_bytes()
    pack = json.loads(raw)
    group, = pack["groups"]
    candidate, = group["candidates"]
    require(candidate["path"] == str(Path(path).with_name("candidate.lean.txt")), "candidate location")
    src = (root / candidate["path"]).read_bytes()
    require(blob(src) == candidate["blob"], "candidate blob")
    require(pack["codeai_repair"]["required_versions"] == VERSIONS, "runtime pins")
    return raw, pack, group, candidate, src


def bind():
    path = os.environ["PACK"]
    _, p, _, _, _ = load(Path("."), path)
    base = p["baseline_commit"]
    require(re.fullmatch("[0-9a-f]{40}", base), "baseline SHA")
    require(git(".", "rev-parse", "HEAD") == os.environ["EXACT_HEAD"], "checkout")
    require(git("_policy", "rev-parse", "HEAD") == os.environ["POLICY"], "policy head")
    require(git(".", "rev-parse", base+"^{tree}") == p["codeai_repair"]["baseline_tree"], "base tree")
    require(git(".", "rev-parse", "HEAD:MGAP4D") == git(".", "rev-parse", base+":MGAP4D")
            == p["baseline_mgap4d_tree"], "proof tree")
    git(".", "merge-base", "--is-ancestor", base, "HEAD")
    with open(os.environ["GITHUB_ENV"], "a") as f:
        print("BASE="+base, "DRIVER="+str(Path(path).parent), sep="\n", file=f)


def check(z, spec, head):
    raw, p, group, cand, src = spec
    cfg = p["codeai_repair"]
    names = z.namelist()
    require(len(names) == len(set(names)) and z.testzip() is None, "ZIP inventory / CRC")
    members = {n: digest(z.read(n)) for n in names}
    def obj(n):
        return json.loads(z.read(n))
    def unique(suffix):
        name, = [n for n in names if n.endswith(suffix)]
        return name
    prefix = group["id"]+"/"+cand["id"]+"/"
    require(z.read("fixed-head.txt").decode().strip() == head and z.read("fixed-pack.json") == raw
            and z.read("GREEN/"+group["id"]+".lean") == z.read(prefix+"Candidate.lean") == src, "checkout")
    s, r = obj("summary.json"), obj("GREEN/receipt.json")
    cr = obj(prefix+"receipt.json")
    require(cr["gate_order"] == GATES[:2] and r == {**cr, "gate_order": GATES}, "ordered output")
    require(s["records"] == [r] and s["winners"] == {group["id"]: digest(src)}
            and s["head"] == r["source_head"] == head and s["baseline_tree_preserved"] is True
            and s["baseline_commit"] == p["baseline_commit"] and s["mcp_client_starts"] == 1
            and 2 <= s["mcp_calls"] <= cfg["max_mcp_calls"] and s["independent_ci_success"] is False
            and s["source_promoted"] is False, "single session")
    require(r["blob"] == blob(src) and r["sha256"] == digest(src) and r["group"] == group["id"]
            and r["candidate"] == cand["id"] and r["status"] == "DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY"
            and r["direct_gate"] == r["mcp_gate"] == "SUCCESS" and r["exit_code"] == 0
            and r["direct_called"] is True and r["mcp_called"] is True
            and r["direct_log_sha256"] == members[prefix+"direct.log"], "candidate proof")
    decl = group["declarations"]
    expected = {n: STANDARD for n in decl}
    a = r["direct_audit"]
    require(decl and len(expected) == len(decl) and a == r["mcp_audit"] and a["axioms"] == expected
            and a["audited_declarations"] == decl and a["warning_count"] == a["error_count"] == 0
            and a["sorryAx"] is False, "axiom audit")
    for field, origin in (("full_source_evaluation","real_lean_mcp"),("direct_full_source_evaluation","direct_lean")):
        ev = r[field]
        require(ev == obj(prefix+field.replace("_","-")+".json") and ev["origin"] == origin
                and ev["source_sha256"] == digest(src) and ev["complete"] is True and ev["terminal"] is True
                and ev["expected_declarations"] == ev["accounted_declarations"] == len(decl)
                and not ev["all_diagnostics"] and [row["name"] for row in ev["rows"]] == decl
                and all(row["status"] == "AXIOM_OBSERVED_STANDARD_ONLY" and row["axioms"] == STANDARD
                        and not row["diagnostics"] for row in ev["rows"]), origin)
    parent = obj(unique("-parent-reobservation.json"))
    support = unique("-support-reobservation.json")
    pub = obj("publication-receipt.json")
    history = obj("parent-history-receipt.json")
    ready = obj("mcp-import-readiness.json")
    require(parent["canonical"] == obj(support)["canonical"] == pub["canonical"] == history["canonical"]
            == p["baseline_commit"] and history["actual_archive_checked"] is True
            and parent["fresh_new_root_axioms"] is True and parent["actual_archive_checked"] is True
            and parent["source_blob"] == cfg["parent"]["source_blob"]
            and parent["axioms"] == {n: STANDARD for n in cfg["parent"]["declarations"]}
            and obj(support)["axioms"] == {n: STANDARD for n in cfg["support_declarations"]}
            and pub["success"] is True and pub["cache_validation"] == "exact_no_build_imports_success"
            and ready["success"] is True and ready["candidate_evaluated"] is False, "parent and imports")
    require(any(all(v.get(k) == x for k,x in VERSIONS.items())
                for v in obj("actual-mcp-package-versions.json")["observed"]), "MCP versions")
    repairs = [n for n in names if n.endswith("-repair.json")]
    rev = int(re.search(r"R(\d+)A\d+$",cand["id"])[1])
    require(set(repairs) == {group["id"].lower()+"-r%d-repair.json"%i for i in range(1,rev)}
            and all(obj(n)["statements_preserved"] == len(decl) and obj(n)["new_blob"] == blob(src)
                    for n in repairs), "repair receipts")
    stable = repairs + [support,"parent-history-receipt.json","publication-receipt.json","verified-archive-index.json"]
    return {"members":members, "audit":a, "stable":{n:members[n] for n in stable},
            "mcp_seconds":r["mcp_seconds"], "direct_seconds":r["direct_seconds"]}


def compare(x,y):
    for key in ("id","runner_id","runner_name"):
        require(x[key] and y[key] and x[key] != y[key], "distinct "+key)
    require(x["audit"] == y["audit"] and x["stable"] == y["stable"], "cross-runner evidence")


def certify():
    head, policy = os.environ["EXACT_HEAD"], os.environ["POLICY"]
    require(git(".","rev-parse","HEAD") == policy and git("_source","rev-parse","HEAD") == head, "exact checkouts")
    spec = load(Path("_source"),os.environ["PACK"])
    run = int(os.environ["GITHUB_RUN_ID"])
    attempt = int(os.environ["GITHUB_RUN_ATTEMPT"])
    def fetch(path, binary=False):
        data = subprocess.check_output(["gh","api","repos/{owner}/{repo}/actions/"+path])
        return data if binary else json.loads(data)
    info = fetch(f"runs/{run}")
    require(info["head_sha"] == policy and info["run_attempt"] == attempt
            and info["event"] == "pull_request", "run identity")
    jobs = fetch(f"runs/{run}/attempts/{attempt}/jobs?per_page=100")["jobs"]
    artifacts = fetch(f"runs/{run}/artifacts?per_page=100")["artifacts"]
    results = {}
    for lane in LANES:
        job, = [j for j in jobs if j["name"].split(" / ")[-1] == "R14 "+lane]
        require(job["conclusion"] == "success" and job["run_id"] == run
                and isinstance(job["runner_id"], int) and job["runner_id"] > 0, "runner")
        for name in ("Bind checkout and exact proof pack","Exact root, fixed candidate and source preflight",
                     "Verify actual canonical publication and historical parent archives",
                     "Restore pinned R14 evaluator and test fixed CodeAI boundary",
                     "Reobserve parent and support axioms and explicitly build unchanged import targets",
                     "Actual same-session Lean MCP full-source observation then direct Lean","Preserve full lane evidence"):
            require(any(t["name"] == name and t["conclusion"] == "success" for t in job["steps"]), name)
        art, = [a for a in artifacts if a["name"] == f"r14-{lane}-{run}-{attempt}"]
        require(not art["expired"] and art["workflow_run"]["head_sha"] == policy
                and art["workflow_run"]["id"] == run, "artifact run")
        b = fetch(f'artifacts/{art["id"]}/zip',True)
        require(len(b) == art["size_in_bytes"] and "sha256:"+digest(b) == art["digest"], "artifact integrity")
        with zipfile.ZipFile(io.BytesIO(b)) as z:
            results[lane] = dict(check(z,spec,head), artifact=art["id"], sha256=digest(b),
                                 **{k:job[k] for k in ("id","runner_id","runner_name","started_at","completed_at")})
    compare(*results.values())
    receipt = dict(schema="paired-r14-v1",run=run,attempt=attempt,policy=policy,head=head,
                   root=spec[1]["baseline_commit"],source_blob=blob(spec[-1]),source_sha256=digest(spec[-1]),
                   lanes=results,source_promoted=False,benchmark=head != policy,
                   independent_ci_success=head == policy)
    Path("paired-receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    for n,x in results.items():
        print(n,x["runner_id"],len(x["members"]),x["mcp_seconds"],x["direct_seconds"])


# Re-key only after an exact relay, an unchanged math tree and checked imports.
CI_PATHS = {".github/workflows/pr-lean-fast-check.yml", ".github/workflows/lean-paired-r14.yml",
            "scripts/lean_paired_r14.py",
            "scripts/test_lean_paired_r14.py", "docs/LEAN_PAIRED_R14.md"}


def identity():
    import lean_certified_merge_relay_v1 as relay
    base = relay.sha(os.environ["CHECK_CHANGED_LEAN_BASE_REF"])
    changes = set(git(".", "diff", "--name-only", base, "HEAD").splitlines())
    if (changes and changes <= CI_PATHS and
            relay.math_binding(relay.binding("HEAD")) == relay.math_binding(relay.binding(base))):
        relay.output("same", "true")


def imports():
    import lean_certified_merge_relay_v1 as relay
    require(os.environ["ACTUAL"] == os.environ["EXPECTED"], "exact predecessor project key")
    base = relay.sha(os.environ["CHECK_CHANGED_LEAN_BASE_REF"])
    build = Path(".lake/build")
    receipt = json.loads((build/"lean-certified-relay-v1-receipt.json").read_bytes())
    origin = relay.sha(receipt["merged_commit"])
    git(".", "merge-base", "--is-ancestor", origin, base)
    require(set(git(".", "diff", "--name-only", origin, base).splitlines()) <= CI_PATHS
            and receipt["binding"] == relay.binding(origin)
            and relay.math_binding(receipt["binding"]) == relay.math_binding(relay.binding(base))
            == relay.math_binding(relay.binding("HEAD"))
            and receipt["cache_validation"] == "exact_no_build_imports_success", "predecessor receipt")
    for entry in receipt["files"]:
        path = build / relay.safe_artifact_path(entry["path"],receipt["leaves"])
        require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(build.resolve())
                and path.stat().st_size == entry["size"] and digest(path.read_bytes()) == entry["sha256"],
                "unchanged published artifact")
    require(receipt["leaves"] and all(relay.LEAF.fullmatch(x) for x in receipt["leaves"]), "leaf paths")
    subprocess.run(["lake","build","--no-build",*(x[:-5].replace("/",".") for x in receipt["leaves"])],
                   timeout=300,check=True)
    print("Verified exact predecessor and no-build imports",base)


if __name__ == "__main__":
    {"bind":bind,"certify":certify,"imports":imports,"identity":identity}[sys.argv[1]]()
