# Exact enumeration and classification of minimum dominating sets in three families of rectangular grids

**Research manuscript, 27 December 2026. English edition of the original proof archive.** AI-assisted mathematics; the original main proof was checked by the Lean 4.19.0 kernel. No claim of priority or peer-reviewed status is made.

## Abstract

We resolve all three parts of Conjecture 1 in Su et al., *Dominion on Grids* (2024), determining both the domination number and the number of distinct minimum dominating sets of rectangular grids of widths 5, 6 and 7 on the specified length progressions. We also classify all minimum sets explicitly by overlapping alternating blocks and, for width 5, independent end modifications and five exceptional configurations. Three proofs are presented: a finite-state translation certificate with truncated counts, an exact-count fixed-point proof on the active part of the transfer graph, and a system of local inequalities and equality-count capacities, the latter formalised in Lean. As an independent extension, we give fifteen rational generating functions for the number of minimum dominating sets at all positive lengths for these three widths.

## 1. Definitions and theorem

Let $G_{m,n}=P_m\square P_n$ have vertex set $\{1,\ldots,m\}\times\{1,\ldots,n\}$, with edges joining pairs at Manhattan distance one. The boundary does not wrap around. A subset $S$ dominates the graph if each vertex has distance at most one from some vertex of $S$. Define $\gamma(m,n)$ to be the smallest cardinality of any dominating subset and $\zeta(m,n)$ to be the number of distinct vertex subsets attaining that cardinality. Coordinate subsets are counted separately even if related by a reflection or rotation; inclusion-minimal sets of greater cardinality are not counted.

**Theorem 1.** For every integer $k\ge1$ the following hold.

| Width | Length | $\gamma$ | $\zeta$ |
|---:|---:|---:|---:|
| 5 | $5k+1$ | $6k+2$ | 13 if $k=1$; 8 if $k\ge2$ |
| 6 | $7k+1$ | $10k+2$ | 2 |
| 7 | $3k+1$ | $5k+2$ | 2 |

The last column answers Conjecture 1(a)–(c) of [1], §3. The proof independently establishes the domination numbers and does not assume an earlier formula for them.

## 2. The exact column transfer

Let $R=\{1,\ldots,m\}$. Represent a column of selected vertices by its row set $X\subseteq R$, and put $V(X)=\{i\in R:\exists a\in X,\ |i-a|\le1\}$.

Reading columns from left to right, require that every vertex before the last column be dominated. The state $(X,U)$ records the last selected row set $X$ and its as-yet undominated rows $U$, with $U\cap V(X)=\varnothing$. The state of the empty word is $(\varnothing,\varnothing)$. A new column $Y\subseteq R$ is permitted if and only if $U\subseteq Y$; the target state and edge weight are respectively

$$
\bigl(Y,R\setminus(V(Y)\cup X)\bigr),\qquad |Y|.
$$

Indeed, an uncovered vertex of the preceding column can only be covered by a selected vertex in the same row of the new column, and the vertices of the new column currently covered are exactly $V(Y)\cup X$. The same convention gives the correct first-column boundary. A word is accepted at precisely those states with $U=\varnothing$. There is a bijection between accepted paths from the initial state and dominating subsets: the target state's first coordinate determines the next column uniquely. For example, the successive columns $\{1,3\},\{5\},\{2\}$ at width 5 give states $(\{1,3\},\{5\})$, $(\{5\},\{2\})$, $(\{2\},\{4\})$. The Lean word representation prepends columns rather than appending them; horizontal reflection preserves domination and cardinality.

For state $s$, let $d_n(s)$ denote the minimum weight of a path of length $n$ ending at $s$, with value infinity when unreachable, and $c_n(s)$ its number of minimum paths, zero when unreachable. Initialise the empty state to $(0,1)$ and all others to $(\infty,0)$. If $w_{st}$ denotes the edge weight, the exact update is

$$
d_{n+1}(t)=\min_{s\to t}(d_n(s)+w_{st}),\qquad
c_{n+1}(t)=\sum_{s\to t:\ d_n(s)+w_{st}=d_{n+1}(t)}c_n(s).
$$

All equal-cost incoming possibilities are retained. More expensive prefixes at the same state can never become optimal after an extension because possible suffixes and their weight increments depend only on the state. The prefix classes at distinct predecessors are disjoint, so the tie counts add without duplication. The same minimum-and-tie-sum operation over accepting states gives $(\gamma,\zeta)$.

## 3. First proof: translation of complete truncated tables

For counts only, use $h(c)=\min(14,c)$, leaving all costs intact. Since $h(a+b)=h(h(a)+h(b))$, per-step truncation yields exactly the truncation of the true output. Any output below 14 is therefore exact. Let $D_n$ be the full truncated table, let $A$ be one column update, and let $E$ be the final minimum-and-tie-sum operation. Define $\tau_q$ to add $q$ to each finite cost, leaving counts and unreachable coordinates unchanged. Uniform translation preserves all comparisons and ties; thus $A\tau_q=\tau_q A$ and $E\tau_q=\tau_q E$. If $D_{b+p}=\tau_q D_b$, then for each $j\ge0$,

$$
D_{b+p+j}=A^jD_{b+p}=A^j\tau_qD_b=\tau_qD_{b+j}.
$$

The complete finite certificates, not merely accepting entries, are in the original file data/tables.jsonl and can be recomputed by the original module src.frontier. Put $b=pK+1$. The values are:

| $m$ | $p$ | $q$ | States | Edges | $K$ | $b$ | $b+p$ | All short outputs $(\gamma,\zeta)$, for $1\le k\le K$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 5 | 5 | 6 | 99 | 1699 | 4 | 21 | 26 | (8,13), (14,8), (20,8), (26,8) |
| 6 | 7 | 10 | 239 | 7345 | 3 | 22 | 29 | (12,2), (22,2), (32,2) |
| 7 | 3 | 5 | 577 | 31755 | 8 | 25 | 28 | (7,2), (12,2), (17,2), (22,2), (27,2), (32,2), (37,2), (42,2) |

Each table comparison establishes the translation identity above, and all accepting minimum counts in the relevant short list are below 14. Induction from $k=K$ gives drift $q$ in minimum weight and an unchanged exact count. The earlier required lengths appear explicitly in the table. This proves Theorem 1.

The self-contained verifier verify.py uses an independent representation: last two selected columns $(a,s)$. Appending $t$ requires $a\cup V(s)\cup t=R$ and produces $(s,t)$; a first column $t$ begins in $(\varnothing,t)$. An extra empty column at the right enforces the last-column condition. For fixed $s,t$, feasible predecessors are precisely $a\supseteq R\setminus(V(s)\cup t)$. The bitwise accumulation combines disjoint classes, according to presence or absence of a row in $a$, retaining exact counts and truncating only at comparison time. Because of the extra column, the three comparison pairs are 22/27, 23/30 and 26/29. All $1024+4096+16384=21504$ coordinates and short lengths were checked. This verifier does not import the frontier implementation or read its output as a certificate.

## 4. Second proof: six exact active-state fixed points

This approach requires no truncated counts. First verify the full cost-vector equality $d_{b+p}=d_b+q$, with infinity preserved. The same translation argument shows that costs translate every $p$ steps thereafter. At time $n$, call $s\to t$ a tight edge if $d_n(s)+w_{st}=d_{n+1}(t)$, among reachable states. Tight edges and the minimum accepting states therefore repeat with period $p$. Exact counts propagate only along tight edges.

Use phase $i$ for length $b+i$, taken modulo $p$. Starting from all minimum accepting states at phase zero, take the backwards closure under tight edges, including the edge from phase $p-1$ to phase zero (where the target cost is that at $b+p$). Call the resulting phase-labelled states active. Every tight predecessor of an active state is active. Hence on this closure one full period is a fixed linear map on the phase-zero exact count vector. If that entire vector is the same at $b$ and $b+p$, the linear map fixes it, and its subsequent iterates and accepting sum are constant.

Use decimal masks with row $i$ represented by bit $i-1$. The check results are as follows; a triple lists the two state coordinates and its exact count. In all six cases the phase-zero active states are precisely the optimal accepting states.

| Representation | Width | Comparison lengths | Active phase-labelled states | Entire phase-zero vector |
|---|---:|---:|---:|---|
| Frontier | 5 | 16 to 21 | 12 | (4,0,4), (5,0,2), (20,0,2) |
| Frontier | 6 | 15 to 22 | 14 | (10,0,1), (20,0,1) |
| Frontier | 7 | 16 to 19 | 6 | (20,0,1), (34,0,1) |
| Two-column | 5 | 16 to 21 | 13 | (1,20,2), (16,5,2), (17,4,4) |
| Two-column | 6 | 15 to 22 | 14 | (1,20,1), (32,10,1) |
| Two-column | 7 | 19 to 22 | 6 | (8,34,1), (65,20,1) |

Unlike the previous two-column calculation, here acceptance is direct: $a\cup V(s)=R$, without an additional empty column. The map from two-column to frontier states is $(a,s)\mapsto(s,R\setminus(V(s)\cup a))$. At width 5, phase 4, the states $(2,17)$ and $(8,17)$ both map to $(17,4)$, explaining the 13 versus 12 active-state sizes. The phase-zero sum is respectively 8, 2 or 2 for each representation; the exact weight drift is respectively 6, 10 or 5. Earlier required lengths have already been checked in the preceding short table. The original verify_active.py reproduces these six fixed points using exact integer arithmetic; its output is data/active.log. This provides a second proof of Theorem 1, distinct from the Lean local certificate proof below.

## 5. Structural theorem: all minimum sets

**Theorem 2.** The following construction enumerates every minimum dominating set of the three families in Theorem 1 exactly once.

Write each selected row set as a string of row indices, so that 13 denotes $\{1,3\}$ (mask 5). Define the forward blocks:

~~~text
Width 5:  13  5   2  4  1  35
Width 6:  24  6  13  5  2  46  1  35
Width 7:  35 17   4 26
~~~

Each block and its reversal dominate their own rectangle of length $p+1$ and weight $q+2$. Choose either orientation for the first block and then alternate orientations. Identify the last column of each block with the identical first column of the next. Every shared column has two selected vertices. Exactly $k$ blocks give length $k(p+1)-(k-1)=pk+1$ and weight $k(q+2)-2(k-1)=qk+2$. Every vertex belongs to a fully dominated block. At widths 6 and 7 the two initial orientations give different first columns, so there are exactly two distinct constructed solutions.

At width 5 the first two columns may independently be replaced by 3 15 and the last two by 15 3. For either orientation, the four combinations of end changes in a single block preserve its weight and its domination; each is a finite check using the definition. The changes affect only the end blocks when more than one block is used. The third column (row 2 or row 4) distinguishes the initial orientation, and the first and last columns being the singleton row 3 distinguish the two independent choices. Thus eight distinct sets result. When $k=1$, the following five additional words are dominating of weight 8 and pairwise distinct and distinct from those eight:

~~~text
3 15 3 1 45 2        2 45 1 3 15 3
3 15 3 5 12 4        4 12 5 3 15 3
3 15 3 3 15 3
~~~

All finite assertions about individual blocks and exceptional words are checked by decide in original/formal/Blocks.lean. The counts in Theorem 1 prove that these lists are complete. Alternatively, the argument in the following section proves both Theorems 1 and 2 without using either the truncated-table proof or the active-state proof.

## 6. Third proof: local potential and equality-count certificates

Give every state at layer $n$ nonnegative integer labels $H_n(s),C_n(s)$, taking $H=0$ to exclude a state. The invariant asserts that any legal prefix $w$ of length $n$ and weight $W$ ending at $s$ satisfies $H_n(s)>0$ and

$$
32+2pW\ge H_n(s)+2qn. \tag{1}
$$

Additionally at most $C_n(s)$ prefixes attain equality in (1). Initially only the empty state has positive label, with $(H,C)=(32,1)$. For each edge $s\to t$ with $H(s)>0$, check

$$
H'(t)>0,\qquad H(s)+2p w_{st}\ge H'(t)+2q. \tag{2}
$$

For every target state also require the sum of $C(s)$ over predecessors attaining equality in (2) to be at most $C'(t)$. Adding (1) and (2) gives the invariant for the next layer; equality in the sum demands equality in both inequalities. For each fixed source and target, the target uniquely specifies the added column. Thus one equality prefix contributes at most one equality extension, and summing over disjoint predecessor classes yields the stated cardinality cap. Induction proves the invariant.

The finite labels in original/data/potentials.json contain entries [X,U,H,C]; unlisted states have both labels zero. At width 5 layers 0 through 8 are checked; at widths 6 and 7 layers 0 through 2 are checked. The last layer is also verified as a transition to itself, permitting arbitrary further iterations. The total number of examined positive-label outgoing edge instances, including self-transitions of the stable layer, is 64,685 (12,519, 10,090 and 42,076 by width).

For accepting states with $H>0$, check $H\ge T$, where $T=32+2(2p-q)$. Sum $C$ over accepting states with $H=T$. The terminal checks give:

| Width | Layer used | $T$ | Equality capacity |
|---:|---|---:|---:|
| 5 | 6 | 40 | 13 |
| 5 | 8 and thereafter | 40 | 8 |
| 6 | 2 and thereafter | 40 | 2 |
| 7 | 2 and thereafter | 34 | 2 |

When $n=pk+1$, the identity $32+2p(qk+2)=T+2qn$ holds. Consequently (1) implies $W\ge qk+2$ for every dominating set. If equality holds, then $H=T$ and (1) is an equality, so there are at most the tabulated number of such sets. The explicit distinct constructions in Section 5 attain each upper bound. Width 5 uses layer 6 for $k=1$ and the stable layer for $n\ge11$; widths 6 and 7 have first required lengths 8 and 4. This proves both theorems.

For example, in the stable layer of width 7 the path $(20,0)\to(65,8)\to(8,34)\to(34,0)$ has labels $34,36,32,34$, edge weights $2,1,2$, and each state has one capacity mark. All three edge inequalities are equalities, beginning with $34+6\cdot2=36+10$.

The certificate generator proposes labels from $p d_n-qn$ evaluated on finite prefixes, doubled, with some non-equality states lowered by one. Its method of proposing labels is not a logical premise: only initial, local edge, equality-capacity and terminal checks are used. The independent verify_bounds.py evaluates the conditions using row sets. This is the mathematical argument underlying the original main Lean proof.

## 7. Formalisation and verification boundary

The original formalisation uses Lean 4.19.0, commit 6caaee842e94, and only the bundled standard library (no Mathlib). The coordinate-level entry in original/formal/Coordinates.lean is:

~~~lean
Grid.Coordinates.conjecture1 (k : Nat) (hk : 1 ≤ k) :
  Grid.Coordinates.Result 5 (5 * k + 1) (6 * k + 2) (if k = 1 then 13 else 8) ∧
    Grid.Coordinates.Result 6 (7 * k + 1) (10 * k + 2) 2 ∧
    Grid.Coordinates.Result 7 (3 * k + 1) (5 * k + 2) 2
~~~

A selection is a function Nat → Nat → Bool, false outside the rectangle, with zero-based coordinates. Domination requires every in-rectangle coordinate to have some selected coordinate at Manhattan distance at most one, using the sum of opposite natural-number truncated differences to express absolute differences. The cardinality counts selected entries among all rectangle coordinates. Result m n g z asserts that every dominating selection has cardinality at least g, z is positive, and there exists a list of length z with no duplicates whose membership condition is exactly domination and cardinality g, universally quantified over selections. Positivity ensures the optimum is attained. The latter equivalence and absence of duplicates prove the exact enumeration rather than merely a lower or upper bound on the count.

The modules Grid and Paths establish the column semantics and complete, duplicate-free feasible paths. Glue and Blocks establish the distinct constructions. Energy formalises the potential and equality-capacity invariant of Section 6. Scan and Reflection translate finite checks into local conditions. A label H is encoded in a natural number at byte offset $2^m X+U$, and repeated marks encode capacity C. Numbers5, Numbers6, Numbers7 and Steps5, Steps6, Steps7 verify the finite certificates by decide +kernel. Proof combines upper and lower bounds and establishes Grid.conjecture1 and Grid.classification5, Grid.classification6 and Grid.classification7. Finally, view_inj, view_surj, view_dom and view_weight establish the bijection of fixed-length column words and coordinate selections, preserving domination and cardinality. The three classification theorems state the exact iff: membership in the relevant construction list is equivalent to having length p(j+1)+1, being dominating and having weight q(j+1)+2, for every natural j.

Recorded clean compilation and replay outputs are original/data/lean.log and original/data/statements.log. The main theorem, the coordinate theorem and the three classification theorems use only propext, Classical.choice and Quot.sound; there is no sorry, added axiom or compiler Boolean evaluation dependency in this route. The original replay rechecked 472 safe declarations across 15 core modules according to their direct import dependencies, using Lean's own kernel (not a second kernel implementation). The original archive also independently compiles Grid.Periodic.conjecture1, corresponding to Section 3. Its three finite certificate computations use native_decide, introducing the additional trust dependency Lean.ofReduceBool. The main route does not import this alternative. The exact six active-state fixed-point program checks in Section 4 are separate Python certificates, and are not claimed to be independently formalised. All original statements and verification logs are preserved unchanged.

The original 21 tests include exhaustive subset enumeration for small grids, complete vertex-level branch searches for 5×6, 5×11, 6×8, 7×4 and 7×7, and comparison with the stated solutions. Negative tests reject a deliberately altered nonterminal count, a reduced equality capacity and an early comparison point at which only the scalar answers match.

## 8. Supplement: fifteen generating functions for all positive lengths

For each of the three widths fix its corresponding $p=5,7,3$. Write each positive length uniquely as $n=r+pj$ with $1\le r\le p$ and $j\ge0$, and define

$$
F_{m,r}(x)=\sum_{j\ge0}\zeta(m,r+pj)x^j.
$$

Let $C_n$ be the complete untruncated minimum-path count vector of Section 2. For an integer polynomial $L(x)=\sum_{i=0}^d L_i x^i$ with $L_0=1$, verify the componentwise identities

$$
d_{b+p}=d_b+q,\qquad \sum_{i=0}^d L_i C_{b+(d-i)p}=0. \tag{3}
$$

Use $A=1-x$, $B=1+x$, $Q=1-2x^2-x^3-2x^5$. The finite certificates are:

| Width | $p$ | $q$ | $b$ | $L$ | $d$ | $b+dp$ |
|---:|---:|---:|---:|---|---:|---:|
| 5 | 5 | 6 | 29 | $A^5$ | 5 | 54 |
| 6 | 7 | 10 | 27 | $A^5$ | 5 | 62 |
| 7 | 3 | 5 | 36 | $A^3B^2Q^3$ | 20 | 96 |

The first identity implies that, from b onward, the tight-edge transfer matrix $M_n$ and optimal-acceptance row $E_n$ are periodic modulo p. Since $C_{n+1}=M_n C_n$, advancing all terms of the second identity by one multiplies each term by the same matrix. Therefore the identity remains true with b replaced by every $n\ge b$. Applying the same optimal-acceptance row gives the identical relation for $\zeta(m,n)=E_n C_n$. For $r+pj\ge b+dp$, take $n=r+pj-dp$ to obtain $[x^j](L F_{m,r})=0$. The earlier exact scalar counts, convolved with L, thus determine the entire numerator. Cancel common factors over the rationals and normalise the denominator to constant coefficient 1. The following table gives the resulting fraction $F_{m,r}=N/D$; the numerator list is ordered by increasing degree.

| Width | r | D | Leading eventual polynomial coefficient | Coefficients of N |
|---:|---:|---|---|---|
| 5 | 1 | $A$ | 8 | [3, 10, -5] |
| 5 | 2 | $A^5$ | 27 | [2, -7, 2672, -7714, 9423, -4985, 1114, 198, -55] |
| 5 | 3 | $A^4$ | 36 | [1, 340, -457, 12, 513, -244, 51] |
| 5 | 4 | $A^3$ | 36 | [52, 13, -102, 126, -10, -7] |
| 5 | 5 | $A^2$ | 24 | [22, 6, -14, 10] |
| 6 | 1 | $A$ | 2 | [1, 1] |
| 6 | 2 | $A^3$ | 64 | [17, 128, -128, 134, -23] |
| 6 | 3 | $A^5$ | 1024/3 | [2, 4673, 3944, -18867, 34140, -23577, 9166, -1289] |
| 6 | 4 | $A^2$ | 316 | [92, 332, -208, 100] |
| 6 | 5 | $A^2$ | 16 | [13, 0, 3] |
| 6 | 6 | $A^4$ | 512/3 | [288, 939, -1660, 2134, -868, 191] |
| 6 | 7 | $A$ | 32 | [34, -2] |
| 7 | 1 | $A$ | 2 | [8, -6] |
| 7 | 2 | $A^2Q$ | Exponential | [2, -1, 26, 16, -33, -32, -18, -56, -18, -12, -6] |
| 7 | 3 | $A^3BQ^2$ | Exponential | [11, 12, 36, 352, 680, -154, -1787, -2288, -1694, -1222, 1492, 3670, 4714, 4452, 4236, 2296, 1724, 512, 340, 24, 18] |

The original verify_series.py independently recomputes the identities using two-column states and checks cross-products of rational polynomials and coprimality. For denominators $D=(1-x)^e$, one has the exact coefficients

$$
\zeta(m,r+pj)=\sum_{i=0}^{\min(j,\deg N)} a_i\binom{j-i+e-1}{e-1},
$$

where $a_i=[x^i]N$. For $j\ge\deg N$ this is a polynomial of degree $e-1$ with leading coefficient $N(1)/(e-1)!$, positive in each such case. In particular the three relevant rows give

$$
F_{5,1}=\frac{3+10x-5x^2}{1-x},\qquad
F_{6,1}=\frac{1+x}{1-x},\qquad
F_{7,1}=\frac{8-6x}{1-x}.
$$

Taking $j=k\ge1$ recovers the three counts of Theorem 1.

### Supplementary formal verification

The theorem Grid.Exact.fifteen in original/formal/Functions.lean proves for each of the fifteen rows that $D(0)=1$ and that $[x^j](D F_{m,r})=[x^j]N$ for every natural $j$; Grid.Exact.zeta_spec connects the count with actual coordinate subsets. The verification directly checks the reduced coefficient identities. The product sequence inherits the homogeneous recurrence, and the initial zero window used to propagate zero coefficients must be after the end of the numerator. The explicit finite calculations extend to lengths 87, 108 and 144 respectively. Their three native_decide calculations introduce Lean.ofReduceBool; original/data/lean_series.log records the successful supplementary compilation with previously compiled dependencies. This is distinct from the core 472-declaration replay. Neither the supplementary theorem nor the separately verified periodic theorem is a premise of the main result. Coprimality, graph structure and the pole and root-interval analysis below are not claims of Grid.Exact.fifteen.

### Exponential growth in width 7

Let $\rho$ be the unique root of $Q$ in $(0,1)$. Strict decrease and a sign change give existence, uniqueness and simplicity. For any complex root $z$, the triangle inequality yields $1\le2|z|^2+|z|^3+2|z|^5$, hence $|z|\ge\rho$. Equality requires $z^2,z^3,z^5$ all to be positive real numbers, implying $z=\rho$. Thus $\rho$ is the unique smallest-modulus root. Put $\lambda=1/\rho\approx1.7235940708$, $v=-\rho Q'(\rho)$, and let $N_2,N_3$ be the corresponding numerators at width 7. Define

$$
C_2=\frac{N_2(\rho)}{(1-\rho)^2v}\approx11.35225,\qquad
C_3=\frac{N_3(\rho)}{(1-\rho)^3(1+\rho)v^2}\approx57.96837.
$$

Coprimality excludes cancellation. Since $Q(x)=v(1-x/\rho)+O((1-x/\rho)^2)$, extracting the highest-order principal part at the dominant pole and observing that all other poles have strictly greater modulus gives

$$
\zeta(7,3j+2)\sim C_2\lambda^j,\qquad
\zeta(7,3j+3)\sim C_3(j+1)\lambda^j
$$

as $j\to\infty$. By contrast, $\zeta(7,3j+1)=2$ for every $j\ge1$.

In the width-7 tight phase graph there are three isomorphic branching strongly connected components, each with 46 vertices and 56 internal edges. Distinguish states (4,80), (5,32) and their vertical reflections. The first-return paths to this four-state set number four and three from the first two representatives, respectively, together with reflected paths. Merging mirror states while retaining multiplicities and marking each three columns by x gives

$$
M(x)=\begin{pmatrix}2x^2&2x^2\\2x^3&x^3\end{pmatrix},\qquad \det(I-M(x))=Q(x).
$$

The original src/structure.py checks the components, and verify_extra.py checks the phase graph, components, first-return paths and certified rational intervals (recorded in data/extras.log). The asymptotic argument follows directly from the rational functions and does not require this structural explanation.

## 9. Reproduction

All the original paths referenced above are relative to the original archive directory. From the directory containing this English manuscript, use the following commands, preferably in a new copy of the archive:

~~~sh
cd original
sha256sum -c SHA256SUMS
python3 verify.py
python3 verify_bounds.py
python3 verify_active.py
python3 -m unittest discover -s tests -v
python3 -m src.lean_data
python3 -m src.blocks 5 1
~~~

These run the independent full-table, row-set local-bound and six active-state checks, the tests, byte-for-byte regeneration comparison of three Lean certificates, and listing of all thirteen width-5, length-6 solutions. Python 3.10 or later and its standard library are sufficient. The two-column width-7 active-state computation is relatively slow. For optional recomputation of data and the supplementary results:

~~~sh
python3 -m src.frontier
python3 -m src.potentials
python3 -m src.direct
python3 verify_series.py
python3 verify_extra.py
~~~

The original outputs correspond to data/tables.jsonl, data/potentials.json, data/direct.log and the corresponding supplementary logs. The original manifest covers 67 delivered files, excluding the manifest itself, and was independently checked after recovery; the accompanying archive's SHA was independently verified as recorded in the publication preparation. A hash check establishes integrity, not mathematical validity.

For the core Lean verification, install official Lean 4.19.0 (release commit 6caaee842e94) and run one of the following commands according to the desired scope:

~~~sh
python3 formal/check.py
python3 formal/check.py --replay --statements
python3 formal/check.py --replay --statements --periodic --series
~~~

The first compiles the main proof in an empty temporary build directory; the second additionally replays the declarations by direct imports and displays the coordinate semantics and axiom dependencies. The third includes the independently compiled periodic and supplementary series proofs, with their extra Lean.ofReduceBool dependency. An explicit executable can be passed with --lean /absolute/path/bin/lean. The build uses a single thread and a large stack and may take several minutes. The archive contains no precompiled proof files. The original replay uses the same Lean kernel, not an independently implemented checker. The original recorded main replay and alternative period run used --replay --periodic, with the statements printed separately; the supplementary log records a separate compile. These are historical checks, not newly executed Lean builds during the English translation.

The full archival reproducer is:

~~~sh
python3 reproduce.py
python3 reproduce.py --lean
~~~

The first verifies archival hashes, runs all 21 test groups and independent integer checks and compares generated files; the second adds main Lean checks and replay and the two supplementary proof routes. The original Chinese 11-page PDF is output/pdf/dominion.pdf; its source is report/main.tex. To rebuild it use python3 report/build.py with XeLaTeX, the stated Noto CJK and DejaVu fonts, ReportLab and pypdf; the recorded versions are Python 3.12.14, ReportLab 4.4.9 and pypdf 6.21.4. The build does not access the network.

## 10. Scope, provenance and references

The exact results concern ordinary rectangular grids, and the structural theorem addresses the three specified progressions. The all-length generating functions concern widths 5, 6 and 7 only. The original literature search through 27 December 2026 covered the source article, citation indexes, preprints and visible AI-assisted mathematical work, and located no complete equivalent answer; some sources were accessible only by abstract, and omissions or unpublished work cannot be excluded. The search bounds and research history appear in original/notes/literature.md and original/notes/log.md. This manuscript is an English edition of the originally recovered proof archive, not a claim of priority, peer review, endorsement or general originality of transfer methods.

1. J. Su, J. Allagan, S. Gao, O. Malomo, W. Gao, and E. Eyob, [*Dominion on Grids*](https://www.mdpi.com/2227-7390/12/21/3408#sec3-mathematics-12-03408), Mathematics 12(21), 3408 (2024), §3 Conjecture 1(a)–(c).
2. S. Mertens, [*Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph*](https://arxiv.org/abs/2408.08053) (2024); the smallest nonzero term of a domination polynomial gives the minimum size and its count. See also [OEIS A350820](https://oeis.org/A350820) for small grid comparisons.
3. Q. F. Stout, [Grid domination problems](https://web.eecs.umich.edu/~qstout/constantques.html), including earlier work by Livingston and Stout on fixed-width grids and minimum-weight paths.
4. T. Bakhodirkhodzhaev, [*Optimal Domination in Periodically Perforated Graphs*](https://doi.org/10.5281/zenodo.25152206), version of 13 December 2026, AI-assisted. The [public article](https://github.com/TimurAutomation/optimal-periodic-domination/blob/main/Article.en.tex) treats optimal walk languages, effective regularity and full-vector identities, with examples on perforated grids; it did not exhibit the three ordinary-grid results in [1].
