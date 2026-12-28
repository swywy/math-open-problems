#!/usr/bin/env python3
"""Build from Lean sources in a new directory. Std only. No network downloads."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = ["Grid","Paths","Glue","Blocks","Energy","Scan","Reflection",
        "Numbers5","Steps5","Numbers6","Steps6","Numbers7","Steps7","Proof","Coordinates"]
SHARED = ["Score","Transfer"]
PERIODIC = ["Certificates","ViaPeriodic"]
SERIES = ["Exact","Linear","Series","Audit","Functions"]
RESULTS = ["Grid.conjecture1", "Grid.classification5", "Grid.classification6",
           "Grid.classification7", "Grid.Coordinates.conjecture1"]


def run(lean, args, env):
    result = subprocess.run([lean, *args], cwd=HERE, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8")
    print(result.stdout,end="",flush=True)
    result.check_returncode()
    if "PANIC" in result.stdout or "sorryAx" in result.stdout:
        raise ValueError("Lean emitted a panic or a placeholder")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",default="lean",help="path to Lean 4.19.0")
    parser.add_argument("--periodic",action="store_true",
                        help="also check separate proof using native_decide")
    parser.add_argument("--replay",action="store_true",
                        help="replay the 15 main modules individually over their direct imports")
    parser.add_argument("--statements",action="store_true",
                        help="also print the definitions, theorem types and dependencies")
    parser.add_argument("--series",action="store_true",
                        help="also prove the 15 coefficient identities with native_decide")
    opts = parser.parse_args()
    found = shutil.which(opts.lean)
    if not found:
        raise SystemExit("Lean 4.19.0 required. Pass its executable with --lean.")
    lean = os.path.abspath(found)
    env = dict(os.environ)
    env["PATH"] = str(Path(lean).parent)+os.pathsep+env.get("PATH","")
    version = run(lean, ["--version"], env)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0 for a reproducible check.")
    with tempfile.TemporaryDirectory(dir=HERE,prefix="lean-check-") as temp:
        env["LEAN_PATH"] = temp
        flags = ["-j1", "-s", "65536", "-DwarningAsError=true"]
        def build(module):
            print("Checking",module,flush=True)
            target = str(Path(temp) / (module+".olean"))
            return run(lean, [*flags,"-o",target,module+".lean"],env)
        text = "".join(build(m) for m in CORE)
        for name in RESULTS:
            expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in text.splitlines():
                raise ValueError(f"missing or unexpected dependency report for {name}")
        print("PASS kernel-checked coordinate theorem, counts and classifications",flush=True)
        if opts.statements:
            run(lean,[*flags,"Statement.lean"],env)
        if opts.replay:
            output = "".join(run(lean,[*flags,"--run","ReplayProof.lean",module],env)
                             for module in CORE)
            if output.count("Replayed ") != len(CORE):
                raise ValueError("incomplete project replay")
            for name in RESULTS:
                if f"Kernel replay PASS {name}" not in output.splitlines():
                    raise ValueError(f"replay inconclusive for {name}")
        if opts.periodic or opts.series:
            for module in SHARED:
                build(module)
        if opts.periodic:
            print("Separate periodic proof (uses Lean.ofReduceBool)",flush=True)
            text = "".join(build(m) for m in PERIODIC)
            expected = ("'Grid.Periodic.conjecture1' depends on axioms: "
                        "[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]")
            if expected not in text.splitlines():
                raise ValueError("periodic proof incomplete")
            print("PASS alternative periodic proof")
        if opts.series:
            print("Separate coefficient identities (uses Lean.ofReduceBool)",flush=True)
            text = "".join(build(m) for m in SERIES)
            for name in ["functions5","functions6","functions7","fifteen"]:
                expected = (f"'Grid.Exact.{name}' depends on axioms: "
                            "[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]")
                if expected not in text.splitlines():
                    raise ValueError(f"series dependency report missing for {name}")
            print("PASS all 15 coefficient identities")


if __name__ == "__main__":
    main()
