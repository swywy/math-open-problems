# Reproducing the proof and its checks

The archive contains the complete project sources and run logs. It omits third-party installations and generated Lean objects. Begin in a fresh extraction on a 64-bit Linux system with Bash, Python 3.10 or newer, Git, elan and standard command-line utilities. The Rust build below is needed for the independent check. PDF compilation is optional.

## 1. Integrity and dependencies

The internal manifest covers all other files in the archive. Run this check before generating new outputs.

```bash
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=2
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
bash tools/get-cache.sh
lake env lean --version
```

The small cache script lists the Mathlib modules imported by this project. If the default cache is unavailable, try `USE_FRO_CACHE=1 bash tools/get-cache.sh`. A local build of the imported modules is also sufficient. The script `tools/reproduce.sh` compiles all project sources that the four roots need. It prepends the project root to the Lean path to find the new objects.

| Component | Version or source revision used |
| --- | --- |
| Lean | [4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0), `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` |
| Mathlib | [v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7), `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| lean4export | [v4.24.0](https://github.com/leanprover/lean4export/tree/f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd), export format 3.1.0 |
| Nanoda | [0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25), Rust 1.88.0 |
| Python | Only the standard library is used by the two audit tools |

`tools/mathlib-manifest.json` is a reference copy of the upstream Mathlib manifest, recording the transitive package revisions. It is distinct from the top-level manifest Lake creates on update. The recorded run used the Lean release, the tagged Mathlib source archive and the prebuilt dependency cache directly via `LEAN_PATH`. No previously compiled project modules were on that path. The Lake commands above are the corresponding installation route for a new checkout.

## 2. Lean-only verification

```bash
lake env bash tools/check-growth.sh
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -s 131072 tools/Targets.lean'
```

The first command compiles the 17 project modules, checks the component results, type-checks the literal statement and replays the project declarations. The second prints the root types and actual axiom dependencies. The file `tools/Match.lean` verifies by direct application that the shorter theorem has the type obtained by expanding the maximum prime power, band, gcd, binomial coefficients, valuations and integer subtraction into standard definitions. It uses no auxiliary lemmas to convert the statement. In `Growth.original`, the additional minimum in Chung's first definition is written out as well.

## 3. Independent checker and full pipeline

Build the two tools in an external directory. These commands use the exact revisions of the recorded run. If they are already installed, just set the two absolute executable paths. The full pipeline below includes the Lean-only steps.

```bash
work=$(mktemp -d)
git clone https://github.com/leanprover/lean4export.git "$work/lean4export"
git -C "$work/lean4export" checkout --detach f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd
(cd "$work/lean4export" && lake build)
git clone https://github.com/ammkrn/nanoda_lib.git "$work/nanoda_lib"
git -C "$work/nanoda_lib" checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd "$work/nanoda_lib" && cargo build --release --locked)
export LEAN4EXPORT="$work/lean4export/.lake/build/bin/lean4export"
export NANODA="$work/nanoda_lib/target/release/nanoda_bin"
lake env bash tools/reproduce.sh
```

The script leaves the reference logs in `logs/` untouched. New logs appear under `build/verification/`. Re-running the export alone after step 2 uses the following commands.

```bash
lake env bash tools/check-nanoda-growth.sh
python3 tools/audit_export.py build/growth.ndjson
```

The four exported roots are `Growth.unbounded`, `Growth.infinitely_many`, `Growth.unbounded_excess` and `Growth.original`. The generated `build/growth.ndjson` in the recorded run had 1,021,544 lines and 53,343,367 bytes. Its SHA-256 was `558487e73c81054bb2b7deda4bd5f6600cf953b728c5d5b2bcb30f19b96cd014`. This digest identifies the recorded serialization. A different exporter, proof term or declaration order can change it. The independent type check is decisive for the exported terms.

## 4. What the evidence establishes

- `logs/growth-clean.log` records the entire clean run. The component logs preserve the build, the literal statement, the axiom output, kernel replay, Nanoda and an independent inspection of the export structure.
- `tools/ReplayGrowth.lean` imports the project's external prerequisites into a fresh environment. It checks the absence of every project declaration there, replays safe declarations in module order using Lean's kernel, and compares the full names, types and values. A fresh elaborator wrapper is used at each module boundary to keep private generated names distinct. The underlying kernel environment persists. All 382 safe declarations passed. The 11 excluded partial helpers named in the log are generated recursion implementations. The replay does not recheck every library declaration.
- Nanoda independently type-checks the exported transitive dependencies. Its configuration sets a hard error on any axiom outside the list `propext`, `Classical.choice`, `Quot.sound`. The result was **11,572 declarations checked with no errors**. Its pretty printer hides proof bodies and can reuse binder names. Read the Lean source for the unabridged terms and intended names.
- `tools/audit_export.py` follows types and bodies from the four roots, treating each mutual inductive block as a unit. It recomputes the declaration count, rejects unexpected or unused axioms and checks that all named declarations are reached. These include `Nat.factorization_choose` and `Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add`. This Python tool inspects dependencies only. It does not perform dependent type checking.
- No project axiom, `sorry`, `native_decide` or `Lean.trustCompiler` is used. The proof uses ordinary proof terms checked by the kernel. Execution still relies on the implementations of the kernels, their build and runtime environments and hardware. Comparing the independent check with the original theorem also requires a faithful export. Neither check determines whether the mathematical formulation captures the question or establishes research priority.

## 5. Original binary family

The earlier explicit q = 2 result is retained independently. Its commands, certificate and totals are separate.

```bash
python3 tools/verify.py
lake env bash tools/check.sh
lake env bash tools/check-nanoda.sh
```

The optional original search used NumPy and SymPy. Verification needs neither. The binary Lean proof uses `decide +kernel` for its explicit finite certificate. Its five roots yielded 170 replayed project declarations, 5 excluded helpers and 7,407 declarations in Nanoda. See `logs/axioms.log`, `logs/replay.log`, `logs/nanoda.log` and `logs/verify.log`. These numbers apply only to this separate family. No part of the arbitrary-prime proof depends on this finite certificate.

## 6. English paper

```bash
bash tools/build-paper.sh
```

The manuscript is in `report/Unbounded.tex`. The script uses pdfLaTeX twice with shell escape disabled, a fixed date and standard LaTeX packages, including MathPazo, Helvetica, Latin Modern, microtype and titlesec. The rebuilt PDF appears at `build/paper/Unbounded.pdf`. The archived manuscript and first-party logs are unchanged. The supplied PDF was produced twice identically with pdfTeX 1.40.26. Different fonts or TeX versions may change its bytes.
