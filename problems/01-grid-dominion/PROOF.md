# A finite-state proof of Conjecture 1 in Dominion on Grids

Jianning Su, Julian Allagan, Shanzhen Gao, Olumide Malomo, Weizheng Gao, Ephrem Eyob, [*Dominion on Grids*](https://doi.org/10.3390/math12213408), Mathematics 12(21), 3408 (2024), §3, Conjecture 1. The research result below is AI-assisted and not peer-reviewed. This independent reconstruction of the proof was checked on 2026-12-28. It is separate from the earlier Lean project, whose verified original archive is now included in `original/`.

## Abstract

We establish the three dominion formulas posed in Conjecture 1 of Su et al. (2024), and derive the corresponding domination numbers. The proof employs a finite-state dynamic program with two consecutive column selections as its state, together with an exact periodicity certificate for the minimum-cost vector and a closure argument for the optimal-path counts. These finite identities yield an induction covering the unbounded grid length. A dependency-free verifier and its actual output accompany the manuscript.

**Keywords:** domination, grid graph, finite-state dynamic programming, min-plus recurrence, exact computation.

## Theorem

Let $P_j$ denote the path on $j$ vertices and $G_{w,n}=P_w\square P_n$ its rectangular Cartesian-product grid. A dominating set in a graph is a vertex subset meeting the closed neighborhood of every vertex. Write $\gamma_{w,n}$ for the minimum cardinality of a dominating set, and $\zeta_{w,n}$ for the number of distinct dominating sets of cardinality $\gamma_{w,n}$. For every integer $k\ge1$,

| Width and length | Minimum cardinality | Count |
|---|---:|---:|
| $w=5,n=5k+1$ | $6k+2$ | 13 if $k=1$, otherwise 8 |
| $w=6,n=7k+1$ | $10k+2$ | 2 |
| $w=7,n=3k+1$ | $5k+2$ | 2 |

This is the whole of Conjecture 1 and additionally gives the minimum cardinalities. We prove the infinite sequences via exact finite states and translation invariance, not extrapolation from numerical examples.

## 1. State recurrence

Identify a column's selected vertices with a subset of $[w]$, encoded by a $w$-bit mask. Write $F=[w]$ for the full row set (bit mask $2^w-1$), and $N(b)=b\cup\{j+1:j\in b, j<w\}\cup\{j-1:j\in b,j>1\}$ for the rows vertically dominated by $b$. In the verifier, these are bitwise OR and truncated shifts. Introduce two artificial empty columns, at indices 0 and $n+1$. A tuple of real-column masks $(b_1,\dots,b_n)$ represents a dominating set exactly when

$$b_{i-1}\cup N(b_i)\cup b_{i+1}=F\qquad(1\le i\le n).$$

A state at length $m$ is $(a,b)=(b_{m-1},b_m)$. A feasible prefix has all real columns strictly before $m$ dominated; there is no requirement yet on the last column. For each state let $D_m(a,b)$ be the minimum total number of selected vertices in such a prefix, or $+\infty$ if none exist. Let $C_m(a,b)$ count the prefixes achieving that minimum, with 0 for infeasible states. Write $0$ for the empty column mask. Initialize $D_1(0,b)=|b|$, $C_1(0,b)=1$ for every $b$, and $D_1(a,b)=+\infty$, $C_1(a,b)=0$ for $a\ne0$.

The only allowed transitions are $(a,b)\to(b,c)$ with $a\cup N(b)\cup c=F$, of weight $|c|$. Therefore

$$D_{m+1}(b,c)=\min_{a:\, a\cup N(b)\cup c=F}(D_m(a,b)+|c|).$$

For each finite target, $C_{m+1}(b,c)$ is the sum of $C_m(a,b)$ over exactly the predecessors that achieve this minimum. Infeasible targets have count 0. These formulas follow by partitioning prefixes by their penultimate state. No nonminimal prefix of a given state can extend to a minimal prefix of a later state because extensions depend only on the state. Every mask sequence is distinct and counted once. The accepting states satisfy $a\cup N(b)=F$. Consequently $\gamma_{w,m}$ is the smallest finite cost over accepting states, and $\zeta_{w,m}$ is the sum of counts on the accepting states attaining that minimum.

## 2. Period certificate and infinite induction

Fix a width. Suppose at length $L$ and period $p$ the entire cost vector satisfies $D_{L+p}=D_L+d$ with $+\infty+d=+\infty$. The transition operator commutes with addition of a constant to all finite entries, hence $D_{m+p}=D_m+d$ for every $m\ge L$ by one-step induction. The finite and infinite positions coincide. At congruent lengths the minimizing accepting-state set $S$ is identical and its cost grows by exactly $d$ per period.

An edge at time $m$ is tight if both costs are finite and $D_{m+1}(t)=D_m(s)+|c|$. By the same cost identity, every tight-edge relation repeats with period $p$ after $L$. The $p$-step update of counts at lengths $L+jp$ is thus multiplication by one fixed nonnegative-integer matrix $M$ whose entry $M_{ts}$ counts tight paths from $s$ to $t$. To compute the accepting counts, it suffices to retain the smallest set $R$ containing $S$ and closed under all the $p$-step tight predecessors. This set is obtained by starting with $S$ and repeatedly adjoining the predecessors (computed backwards one time step at a time within $[L,L+p]$). Closure proves that the count update for every $t\in R$ uses only counts on $R$. If the vectors $C_L$ and $C_{L+p}$ agree on $R$, then this restricted vector is a fixed point: $C_{L+jp}|_R=C_L|_R$ for every $j\ge0$. In particular the accepting count is constant. This proves the all-length claim once the finite identities are checked.

## 3. Exact finite checks

Run `python3 verify.py` (Python 3.10+, without optimization). It implements only the exact recurrences above, compares all $4^w$ entries of each cost vector with its translated vector, computes predecessor closure, and checks equality of all counts on that closure. It also checks all required initial lengths. The actual outputs are in `verification.log`.

| Width | $L$ | $p$ | $d$ | Closure size | Accepting count |
|---|---:|---:|---:|---:|---:|
| 5 | 16 | 5 | 6 | 3 | 8 |
| 6 | 15 | 7 | 10 | 2 | 2 |
| 7 | 19 | 3 | 5 | 2 | 2 |

The initial lengths are 6,11,16; 8,15; and 4,7,10,13,16,19, respectively. Direct evaluation agrees with the theorem in all these cases. The periodicity argument above covers every remaining $k$. This completes the proof subject to the small exact-integer certificate. **Verification boundary:** the present standalone certificate was executed using Python, not formally certified in Lean. The earlier separately completed Lean proof was reported as accepted, and its original source archive has now been transferred to `original/`; the separate manuscript [PROOF-EN.md](PROOF-EN.md) explains the original Lean verification. This independent reconstruction itself makes no Lean claim. No novel priority or peer-review status is asserted.

## Reference

J. Su, J. Allagan, S. Gao, O. Malomo, W. Gao, and E. Eyob. Dominion on Grids. *Mathematics* **12** (2024), no. 21, article 3408. [doi:10.3390/math12213408](https://doi.org/10.3390/math12213408).
