"""Shared fail-closed R2 comparison; root-only edit and narrowly scoped dependency removal."""
STANDARD = {"Classical.choice", "Quot.sound", "propext"}
KEYS = {"module", "name", "kind", "levels", "axioms"}

def req(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def compare(a, b, p, index):
    module = p["files"][index][:-5].replace("/", ".")
    cfg = p["axiom_repair"]
    allowed = {cfg["root"], *cfg["source_observed_dependent_names"]}
    req(len(a) == len(b) == p["expected_counts"][index], "declaration coverage mismatch")
    req([x["name"] for x in a] == [x["name"] for x in b] and
        len({x["name"] for x in a}) == len(a), "name mismatch")
    req(sum(x["kind"] == "theorem" for x in a) == p["expected_theorems"][index], "theorem coverage mismatch")
    changes = []
    for x, y in zip(a, b):
        name = x["name"]
        req(set(x) == set(y) == KEYS and x["module"] == y["module"] == module,
            "inventory schema/scope mismatch " + name)
        req({k: x[k] for k in KEYS - {"axioms"}} == {k: y[k] for k in KEYS - {"axioms"}},
            "declaration kind/universe mismatch " + name)
        old, new = set(x["axioms"]), set(y["axioms"])
        req(len(old) == len(x["axioms"]) and len(new) == len(y["axioms"]), "duplicate axiom")
        req(y["kind"] != "axiom" and new <= STANDARD, "candidate forbidden axiom " + name)
        if old == new:
            req(name != cfg["root"], "root axiom not removed")
            continue
        req(index == cfg["index"] and name in allowed and x["kind"] == "theorem",
            "unapproved axiom difference " + name)
        req(old - STANDARD == {cfg["forbidden"]} and new <= (old & STANDARD),
            "unexpected old axiom or new dependency " + name)
        changes.append({"name": name, "before": sorted(old), "after": sorted(new),
                        "removed": sorted(old - new), "added": sorted(new - old),
                        "root": name == cfg["root"]})
    roots = [c for c in changes if c["root"]]
    req(len(roots) == (1 if index == cfg["index"] else 0), "root removal coverage mismatch")
    return changes
