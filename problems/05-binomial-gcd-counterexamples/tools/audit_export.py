#!/usr/bin/env python3
"""Cross-check a lean4export 3.1.0 stream. This is a dependency audit only.
Use Nanoda for independent type checking. No Mathlib or third-party Python needed.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOTS = ("Growth.unbounded", "Growth.infinitely_many", "Growth.unbounded_excess", "Growth.original")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = (
    "Nat.factorization_choose", "Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add",
    "Growth.prime_for_powers", "Growth.mixed_cosets", "Growth.power_prime",
    "Growth.fix_balanced", "Growth.arrange", "Growth.build_row",
    "Growth.low_form", "Growth.interior_of_cover", "Growth.transfer", "Growth.first_width",
    "Growth.baseline_dvd", "Growth.tight",
    "Chung.MaxPower", "Chung.indices", "Chung.B₁", "Chung.G", "Growth.excess",
    "Nat.Prime", "IsPrimePow", "Nat.gcd", "Nat.choose", "Nat.factorization",
    "Finset.range", "Finset.filter", "Finset.image", "Finset.gcd",
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def edges(tag, data):
    # Nonnegative numbers index expressions. Negative numbers encode named
    # constants (name ID zero is anonymous and never used as a constant).
    if tag == "const":
        return (-data["name"],)
    if tag in ("lam", "forallE"):
        return data["type"], data["body"]
    if tag == "app":
        return data["fn"], data["arg"]
    if tag == "letE":
        return data["type"], data["value"], data["body"]
    if tag == "proj":
        return -data["typeName"], data["struct"]
    if tag == "mdata":
        return (data["expr"],)
    check(tag in {"sort", "bvar", "strVal", "natVal"}, "unknown expression " + tag)
    return ()


def audit(path):
    names, expr, decl, kinds, digest = [()], [], {}, {}, sha256()

    def record(kind, d, group=()):
        i = d["name"]
        check(0 < i < len(names) and i not in decl, f"bad declaration ID {i}")
        check(not d.get("isUnsafe") and d.get("safety", "safe") == "safe", str(names[i]))
        refs = [d["type"]]
        if kind in ("thm", "def", "opaque"):
            refs.append(d["value"])
        for r in d.get("rules", ()):
            refs.extend((r["rhs"], -r["ctor"]))
        # A mutual inductive family is one inseparable declaration block.
        refs.extend(-x for x in group)
        decl[i], kinds[i] = refs, kind

    with path.open("rb") as src:
        for lineno, raw in enumerate(src, 1):
            digest.update(raw)
            j = json.loads(raw)
            if lineno == 1:
                meta = j["meta"]
                check(meta["format"]["version"] == "3.1.0", "unexpected format")
                print("Metadata", json.dumps(meta, sort_keys=True))
            elif "in" in j:
                check(j["in"] == len(names), "nonsequential name")
                x = j["str"] if "str" in j else j["num"]
                names.append(names[x["pre"]] + ((x["str"] if "str" in x else x["i"]),))
            elif "il" in j:
                continue  # universe levels do not introduce declaration references
            elif "ie" in j:
                check(j.pop("ie") == len(expr), "nonsequential expression")
                (tag, data), = j.items()
                expr.append(edges(tag, data))
            elif "inductive" in j:
                block = [(k, d) for k in ("types", "ctors", "recs") for d in j["inductive"][k]]
                group = [d["name"] for _, d in block]
                for k, d in block:
                    record(k, d, group)
            else:
                (kind, d), = j.items()
                check(kind in ("axiom", "def", "thm", "opaque", "quot"), "unknown type " + kind)
                record(kind, d)
    print("SHA256", digest.hexdigest())
    print("Lines", lineno, "expressions", len(expr), "named declarations", len(decl))
    print("Breakdown", dict(sorted(Counter(kinds.values()).items())))
    table = {names[i]: i for i in decl}
    check(len(table) == len(decl), "duplicate fully qualified names")

    def lookup(name):
        ident = tuple(name.split("."))
        check(ident in table, "missing declaration " + name)
        return table[ident]

    ax = {i for i, k in kinds.items() if k == "axiom"}
    check(ax == {lookup(n) for n in AXIOMS}, "unexpected axiom set")
    print("Axioms", sorted(AXIOMS))
    for n in ROOTS:
        check(kinds[lookup(n)] == "thm", "expected theorem " + n)
    for n in ("sorryAx", "Lean.trustCompiler", "Chung.family_counterexample", "Chung.refute_bound"):
        check(tuple(n.split(".")) not in table, "unexpected " + n)

    # Traverse the types and values, including all members of each inductive block.
    reachable, seen = set(), bytearray(len(expr))
    todo = [-lookup(n) for n in ROOTS]
    while todo:
        i = todo.pop()
        if i < 0:
            if -i not in reachable:
                reachable.add(-i)
                todo.extend(decl[-i])
        elif not seen[i]:
            seen[i] = 1
            todo.extend(expr[i])
    print("Root union reaches", len(reachable), "named declarations")
    check(reachable == set(decl), "orphaned declarations")
    check(ax <= reachable, "unreachable axiom")
    for n in REQUIRED:
        check(lookup(n) in reachable, "unreachable " + n)
    print("Verified dependencies", *REQUIRED)
    print("PASS. Export inventory and dependency edges only. Type checking is separate.")


if __name__ == "__main__":
    audit(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("build/growth.ndjson"))
