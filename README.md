# AI-assisted Open Problems in Mathematics

**Five precise research questions · complete proofs or counterexamples · reproducible verification**

**Research archive (28 December 2026).** All five scoped results, including the stronger theorem for problem 05, are accompanied by complete English mathematical proofs and formal source.

[![License: No project license selected](https://img.shields.io/badge/license-not%20selected-lightgrey)](#license-and-notices)
[![Problems](https://img.shields.io/badge/problems-5-blue)](#results)
[![Formal sources](https://img.shields.io/badge/formal-Lean%20%2B%20Nanoda-green)](#formal-statement-index)

A research archive of AI-assisted work performed with GPT-6.3 Astra in Codex Cloud in December 2026, with scholarly  manuscripts prepared , source citations, mathematical arguments, machine-checking records and reproducibility instructions. These are **research manuscripts, not refereed publications**. The listed conclusions are scoped to the cited questions; priority is not established. AI involvement is explicitly disclosed; neither the original problem authors nor any institution is represented as endorsing the results.

## About this archive

This repository documents an assembly of five research investigations spanning graph theory, combinatorics, tilings, partition graphs and binomial coefficients. Each problem is kept in its own directory so that reports, source trees, toolchains, manifests and verification logs remain attributable to the individual investigation.

The archive is intended to make the mathematical claims and evidence easy to inspect:

- **Manuscripts** provide the formal statements and English mathematical arguments.
- **Formal source** records selected definitions and theorems in Lean.
- **Machine-check logs** preserve replay and Nanoda build output.
- **Independent checks** include exact-integer, C++, Python or report-audit certificates where available.
- **Reproduction guides** describe the tools and commands needed to rerun the applicable checks.
- **SHA-256 manifests** allow delivered source archives and selected results to be compared with their recorded digests.

No repository-wide formal build should be inferred from the presence of Lean files. Each problem has a separate toolchain and verification boundary, documented in its own `README.md` and `SHA256SUMS` or `STATUS.md`.

## Results

| No. | Original question | Result / scope | Verification and files |
|---|---|---|---|
| 01 | [Su et al. (2024), Dominion on Grids, Conjecture 1](https://doi.org/10.3390/math12213408) | All three infinite sequences of minimum dominating-set counts | [English proof](problems/01-grid-dominion/PROOF-EN.md) · [Original Lean and verification](problems/01-grid-dominion/original/README.md) · [Independent reconstruction](problems/01-grid-dominion/PROOF.md) |
| 02 | [Xu (2026), Bounds for Maximum Edge-Sums of Trees Under Vertex Labelings and Graceful Labelings, §7](https://www.mdpi.com/2227-7390/14/23/4367#sec7-mathematics-14-04367) | Existence of a bijective labeling with edge-difference sum $n(n-1)/2$; not the graceful tree conjecture | [English proof](problems/02-xu-tree-edge-sum/PROOF-EN.md) · [Lean and Nanoda](problems/02-xu-tree-edge-sum/README.md) · [Report (中文)](problems/02-xu-tree-edge-sum/research-report-zh.pdf) |
| 03 | [Hochberg (2015), The gap number of the T-tetromino, fixed-width questions](https://arxiv.org/abs/1403.6730v2) | Exact minimum gaps at widths 5,7,9,11; four sharp upper bounds; not the general gap-cap conjecture | [English proof](problems/03-t-tetromino-gap/PROOF-EN.md) · [Lean and C++](problems/03-t-tetromino-gap/README.md) · [Report](problems/03-t-tetromino-gap/research-report-zh.md) |
| 04 | [Lyudogovskiy (2026), Degree Maximizers near a Staircase in the Partition Graph, Conjecture 6.1](https://arxiv.org/abs/2612.35794v1) | Two graph-isomorphism stability thresholds and two sharp endpoint edge-count differences | [English proof](problems/04-partition-graph-stability/PROOF-EN.md) · [Lean and Nanoda](problems/04-partition-graph-stability/README.md) · [Report (中文)](problems/04-partition-graph-stability/research-report-zh.pdf) |
| 05 | [Chung (2026), On the greatest common divisor of central binomial coefficients with coprime lower and upper indices, §5 final question](https://arxiv.org/pdf/2612.11603v1#page=11) | Infinite explicit family with excess 2-adic valuation at least 3; stronger theorem: unbounded excess at every prescribed prime, with arbitrarily large even witnesses | [Binary proof](problems/05-binomial-gcd-counterexamples/PROOF-EN.md) · [Full stronger paper (PDF)](problems/05-binomial-gcd-counterexamples/report/Unbounded.pdf) · [LaTeX](problems/05-binomial-gcd-counterexamples/report/Unbounded.tex) · [Lean and Nanoda](problems/05-binomial-gcd-counterexamples/README.md) |

## Formal statement index

| Result | Lean statement(s) | Source file |
|---|---|---|
| 01 | `Grid.conjecture1`, `Grid.classification5/6/7` | [Proof.lean](problems/01-grid-dominion/original/formal/Proof.lean) |
| 02 | `Literal.question` | [Literal.lean](problems/02-xu-tree-edge-sum/formal/Literal.lean) |
| 03 | `Strip.hochberg`, `Strip.allFour`, `Strip.periods`, `Strip.bounds` | [Combined.lean](problems/03-t-tetromino-gap/lean/Combined.lean) |
| 04 | `Staircase.conjecture_6_1` | [Result.lean](problems/04-partition-graph-stability/Staircase/Result.lean) |
| 05 (explicit counterexamples) | `Chung.family_counterexample`, `Chung.refute_bound` | [Chung.lean](problems/05-binomial-gcd-counterexamples/Chung.lean) |
| 05 (arbitrary fixed prime, unbounded excess) | `Growth.original`, `Growth.unbounded`, `Growth.infinitely_many`, `Growth.unbounded_excess` | [Growth.lean](problems/05-binomial-gcd-counterexamples/Growth.lean) |

## Repository map

| Path | Purpose |
|---|---|
| `problems/01-grid-dominion/` | Grid dominion sequences, exact enumeration and an independent reconstruction |
| `problems/02-xu-tree-edge-sum/` | Tree edge-sum labeling construction, formal source and verification logs |
| `problems/03-t-tetromino-gap/` | Fixed-width T-tetromino gap bounds with Lean and C++ certificates |
| `problems/04-partition-graph-stability/` | Partition-graph stability thresholds and exact endpoint counts |
| `problems/05-binomial-gcd-counterexamples/` | Explicit binomial-GCD witnesses and the stronger unbounded-excess theorem |
| `assembly-audit/` | Cross-project assembly notes and selected verification logs |

## How to read an entry

Start with the problem's English proof or published PDF, then use the project README for the trust boundary and reproduction instructions. Lean statements are useful for locating the precise machine-checked conclusion, but they should be read together with the surrounding definition and the log that records how the declaration was checked.

For a quick review, use this order:

1. Read the original-scope column in [Results](#results).
2. Open the English proof or research paper linked for that problem.
3. Inspect the project README and `STATUS.md`, if present.
4. Use the verification guide to distinguish replayed Lean, independent computation and human-readable certificates.
5. Check the relevant SHA-256 manifest before treating delivered files as the original archive.

## Evidence and reproducibility

Each result is in a separate directory to preserve its toolchain and relative paths. `README.md` in each directory explains the mathematics and how to reproduce the proof checks. Original per-project `SHA256SUMS`, logs, third-party notices, and source files for all five results are preserved (result 01 under its `original/` directory); the supplemental reports were separately copied from the delivered files. Result 01 includes a newly reproduced exact computational proof and an explicit all-length induction. All five original ZIP manifests were checked at assembly; the complete replacement archive for result 05 also passed its 66-entry SHA-256 manifest. Results are not represented as re-verified Lean builds by the repository assembler; the individual logs record their original runs. For independent replication, follow the project-level instructions and use the exact Lean and Mathlib versions described there.

For result 05, the final [English research paper](problems/05-binomial-gcd-counterexamples/report/Unbounded.pdf) proves that for every prime $q$, positive integer $T$, and lower bound $B$, there exists an even $n>B$ with $q\parallel n$, neither a prime power nor of the form $2^r+2$, such that the central coprime band is nonempty, $np(n)\mid G(n)$, and $\nu_q(G(n))-\nu_q(np(n))\ge T$. The row can depend on $q,T,B$; the theorem does not assert simultaneous unbounded excess at all primes. The four roots of the stronger theorem passed Lean replay for 382 safe project declarations and an independent Nanoda check for 11,572 declarations including dependencies. Only `propext`, `Classical.choice`, and `Quot.sound` were reported as axioms. The separate explicit binary proof passed replay for 170 and Nanoda for 7,407 declarations; these counts overlap and should not be added. See [verification guide](problems/05-binomial-gcd-counterexamples/REPRODUCE.md) for the trust boundary. For result 01, the original Lean/PDF archive has been recovered byte-for-byte and its manifest of 67 files checked. The independent proof in `PROOF.md` is a separate exact-integer certificate; it is not represented as the original Lean proof.

### Verification status

The repository distinguishes several kinds of evidence:

| Evidence | Meaning |
|---|---|
| Lean replay / build log | The recorded Lean source was checked under the Lean or Mathlib environment described by the project |
| Nanoda check | An independent declaration dependency check was run for the recorded source set |
| Exact-integer or C++ check | A generated or independently implemented certificate was calculated and audited |
| SHA-256 manifest | Archived file bytes match the recorded hashes; this is integrity evidence, not mathematical correctness |
| Human-readable proof | A prose or PDF argument that requires ordinary scholarly review |

Counts and tool outputs are preserved in project logs rather than aggregated into one unverifiable repository-wide score.

## Scope and limitations

- These manuscripts do **not** establish priority.
- They should not be described as peer-reviewed, journal accepted or institutionally endorsed work.
- Original source authors and external organizations are cited for context and are not represented as collaborators unless separately listed below.
- AI-generated text and machine-checked definitions can contain errors; the stored arguments and logs are evidence for review, not a guarantee of correctness.
- A Lean theorem must be interpreted with its actual definitions, imports and axioms; declarations named after an original conjecture may cover only a literal or separately reconstructed statement.
- Independent replication should use the project-level versions and commands and should verify assumptions, declarations and generated certificates directly.

## Research Notes

This repository collects proofs or counterexamples for five open mathematical research problems. Complete mathematical arguments, machine-verification logs, original literature references, and reproducible code are stored in the directory for each problem. The original problem authors are not collaborators on this research. It has not been peer reviewed; independent originality is not guaranteed, and no claim is made to have solved major conjectures beyond the scope stated for each problem. Review is welcome on the basis of precise statements and reproducible evidence.

## Contributing

Reviewers can contribute by checking a scoped statement, auditing an exact certificate, reproducing a build, correcting a citation or identifying an error in a formal or prose argument. Please preserve the distinction between the original source statement and any strengthened or reconstructed result.

Use a focused pull request for each correction and include the relevant project path, command, output or mathematical counterexample. If a change alters a theorem's scope or verification status, update the project README and the corresponding root-table entry together.

## License and notices

Third-party software and materials retain their original notices and license terms. No blanket project license has been selected. Before reusing a report, formal source, generated certificate or third-party dependency, inspect the applicable directory and notice files.

## Collaborators

| Avatar | Collaborator | GitHub | Repository role |
|---|---|---|---|
| <img src="https://avatars.githubusercontent.com/u/110097861?v=4" width="60" height="60" alt="swywy" /> | swywy | [@swywy](https://github.com/swywy) | Repository owner · Admin |
| <img src="https://avatars.githubusercontent.com/u/289752461?v=4" width="60" height="60" alt="rhinolorin-hue" /> | Rhinolorin | [@rhinolorin-hue](https://github.com/rhinolorin-hue) | Collaborator · Write |
