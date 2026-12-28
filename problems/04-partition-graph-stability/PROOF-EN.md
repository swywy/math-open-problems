# Sharp stability thresholds and endpoint edge counts for partition graphs

**AI-assisted research manuscript and formalization companion** · 28 December 2026 (UTC). English translation of the accompanying mathematical proof. The results address the four assertions of Conjecture 6.1 in F. B. Lyudogovskiy, *Degree Maximizers near a Staircase in the Partition Graph* [1, §6, p. 6]. The universal statements have been formally verified in Lean 4.24.0; the supplied proof export was also checked by Nanoda. This manuscript has not undergone peer review, and no claim to priority is made.

## Abstract

For a nonnegative integer $q$, consider the graph whose vertices are ordered pairs of integer partitions of combined size $q$ having the maximum possible combined number of distinct positive part sizes. Two vertices are adjacent when the sum of the cardinalities of the symmetric differences of their two Ferrers diagrams equals two. We prove the two stability assertions and the two exact endpoint edge-count differences conjectured by Lyudogovskiy. The proof gives a common labeling by a pair of staircase orders and four auxiliary partitions. All edges except those at the upper endpoints of the relevant parameter intervals are preserved under simultaneous translation of the two staircase orders. The exceptional edges are classified by their unions and counted exactly. An independent formalization states the conjecture in terms of Mathlib Young diagrams and finite simple graphs. We also derive an auxiliary generating function for the stable edge counts, outside the scope of the formalization.

## 1. Statement of the results

Write $T_a=a(a+1)/2$ and $\delta_a=(a,a-1,\ldots,1)$ for the triangular numbers and staircase partitions respectively, allowing the empty partition $\delta_0$. A partition is identified with its Ferrers diagram, a set of cells with positive integer row and column coordinates. Its size $|P|$ is the number of cells. Let $d(P)$ denote the number of distinct positive row lengths in $P$, and let

$$
D(P,Q)=|P\triangle Q|
$$

be the cardinality of the symmetric difference of two Ferrers diagrams. Put

$$
t=t(q)=\lfloor\sqrt{4q+1}\rfloor-1.
$$

The graph $H(q)$, as defined in equation (2) of [1], has vertex set

$$
X_q=\{(U,V): |U|+|V|=q,\ d(U)+d(V)=t(q)\}.
$$

The partitions in a vertex are ordered. Distinct vertices $(U,V)$ and $(U',V')$ are adjacent precisely when

$$
D(U,U')+D(V,V')=2.
$$

The edge set is undirected. For $k\ge 1$, write

$$
e_\square(k,h)=|E(H(k^2+h))|,
\qquad e_p(k,h)=|E(H(k(k+1)+h))|,
$$

with parameter ranges $0\le h\le k-1$ for the square family and $0\le h\le k$ for the product family. Theorem 1.1 of [1] concerns stability with fixed offset $q$ as the outer staircase order $s$ varies. Here, by contrast, we address the subsequent question of how the graphs $H(q)$ vary with $q$.

**Theorem 1 (Conjecture 6.1 of [1]).** For every integer $h\ge0$, the following assertions hold:

1. The graphs $H(k^2+h)$ are mutually isomorphic for all $k\ge h+2$.
2. The graphs $H(k(k+1)+h)$ are mutually isomorphic for all $k\ge h+1$.
3. The square-family endpoint difference is
   $$
   e_\square(h+1,h)-e_\square(h+2,h)=2h^2+h+1.
   $$
4. If $h\ge1$, the product-family endpoint difference is
   $$
   e_p(h,h)-e_p(h+1,h)=4h^2-2h+2.
   $$

Both differences are strictly positive, so the respective stability thresholds cannot be lowered when an earlier admissible parameter exists. For the product family at $h=0$, the threshold $k=1$ is already the first admissible index; there is no preceding index to compare.

We will prove the theorem by constructing label-preserving bijections between successive graphs and identifying precisely which edges disappear at the initial admissible index.

## 2. A uniform coordinate system

For $t\ge0$, define

$$
w(t)=\min_{a+b=t}(T_a+T_b),\qquad a,b\in\mathbb{Z}_{\ge0}.
$$

If $a\ge b+2$, then

$$
(T_a+T_b)-(T_{a-1}+T_{b+1})=a-b-1>0.
$$

Thus the minimizing ordered pairs are exactly those with $|a-b|\le1$. In particular,

$$
w(0)=0,\qquad w(2k-1)=k^2,\qquad w(2k)=k(k+1)\quad(k\ge1).
$$

The integer $t(q)$ is equivalently characterized by $w(t)\le q<w(t+1)$. Indeed, the successive intervals are $k^2\le q<k(k+1)$ and $k(k+1)\le q<(k+1)^2$, on which $\lfloor\sqrt{4q+1}\rfloor-1$ equals $2k-1$ and $2k$, respectively; the case $q=0$ gives $t=0$.

For a vertex $(U,V)$, call $(a,b)=(d(U),d(V))$ its *profile* and set

$$
u=q-T_a-T_b.
$$

Since a partition with $a$ distinct positive row lengths contains $\delta_a$, we have $u\ge0$. Also $a+b=t$, and hence

$$
T_{a+1}+T_b\ge w(t+1)>q,
\qquad T_a+T_{b+1}\ge w(t+1)>q.
$$

Subtracting $T_a+T_b$ from both inequalities gives

$$
0\le u\le\min(a,b). \tag{1}
$$

### 2.1. Coordinates at a fixed profile

By the staircase coordinates in Lemmas 2.1 and 3.1 of [1], a vertex at this profile is uniquely specified by four ordered partitions $(A,B,C,D)$ of total size $u$. Our convention describes the extensions by rows and by columns, equivalently transposing each of the four partitions used in [1]. Explicitly, the first component is the disjoint union

$$
U=\delta_a\ \dot\cup\
\{(i,a+1-i+p):(i,p)\in A\}
\ \dot\cup\
\{(a+1-j+p,j):(j,p)\in B\}. \tag{2}
$$

The second component is obtained in the same way from $b,C,D$. On the first outer diagonal $i+j=a+2$, the contributions from $A$ and $B$ occupy, respectively, a prefix and a suffix in increasing row order. Their lengths equal the numbers of nonempty rows of $A$ and $B$, respectively. Their total length is at most $a$ by (1), leaving at least one of the $a+1$ outer-diagonal positions unoccupied.

For completeness, we give a direct justification of these coordinates. The diagram of $U$ contains the staircase $\delta_a$ and at most $a$ additional cells. Accordingly, some cell $(i,j)$ with $i+j=a+2$ is absent. Its first $i-1$ rows have length at least $j$, while its remaining rows have length at most $j-1$. There are exactly $a=(i-1)+(j-1)$ distinct positive row lengths. Thus the first $i-1$ rows have strictly decreasing lengths and the positive row lengths below them include every integer from $1$ to $j-1$. The extensions of the upper rows beyond the staircase therefore form a weakly decreasing sequence of nonnegative integers. The analogous extensions of the leftmost $j-1$ columns also form a weakly decreasing sequence: the lower portion contains every smaller positive row length, so the corresponding column heights decrease strictly before the staircase lengths are subtracted. They define $A$ and $B$.

The choice of the absent diagonal cell does not alter the two partitions obtained, since the nonzero extensions occupy only the two ends of the outer diagonal and any intervening positions have zero extensions. Conversely, let $A,B$ be partitions satisfying $|A|+|B|\le a$. Their prefixes and suffixes on the first outer diagonal are disjoint and leave an absent cell. Taking any such cell as a dividing position in (2), the resulting upper row lengths are strictly decreasing and the positive row lengths below the dividing position include precisely all smaller lengths; the upper and left extensions form partitions. The diagram assembled by (2) is a Ferrers diagram with exactly $a$ distinct positive row lengths. This also applies to the empty staircase. The identical argument applies to the second component. It follows that quadruples of total size $u$ give precisely the vertices at the profile, with no ambiguity.

### 2.2. Translation and the baseline graph

We define a *baseline edge* between two vertices at the same profile if the sum of the four symmetric-difference cardinalities between their auxiliary partition labels is two. There are no baseline edges between different profiles.

Consider the change of parameters

$$
(t,q,a,b)\longmapsto(t+2,q+t+2,a+1,b+1), \tag{3}
$$

leaving all four auxiliary partitions unchanged. The residual size $u$ is unchanged because $T_{a+1}+T_{b+1}-(T_a+T_b)=a+b+2=t+2$. Also

$$
w(t+2)=w(t)+t+2,\qquad w(t+3)=w(t+1)+t+3,
$$

so the new offset lies in the correct interval. Every profile at the new offset has both staircase orders positive: otherwise the profile would have cost

$$
T_{t+2}=T_{t+1}+t+2\ge w(t+1)+t+2>q+t+2,
$$

contradicting the new size constraint. Therefore every new profile descends by subtracting one from both orders, recovering an admissible old profile with the same residual size. The translation (3) is a bijection between the vertex sets, and preserves precisely the baseline edges as defined by the labels. On each of the square and product parameter families this translation is the step $k\mapsto k+1$, with $h$ fixed.

## 3. A union criterion for exceptional edges

Regard the two components of each vertex as diagrams on two distinct copies of the cell lattice, so the combined size is $q$. Two vertices of combined size $q$ are adjacent if and only if their componentwise union contains exactly $q+1$ cells in total. Indeed, their combined symmetric-difference cardinality is twice the difference of the union size from $q$.

Every baseline edge is an actual edge of $H(q)$. To see this, take the componentwise unions of the two quadruples of labels and assemble their extensions on the two staircases. The labeled union has total auxiliary size $u+1$. The union of the assembled diagrams has at most $q+1$ cells, since overlaps can only reduce its size. Distinct labels give distinct vertices, each of size $q$, so the union contains at least $q+1$ cells. Thus equality holds.

Conversely, consider any actual edge.

* If its endpoints have distinct profiles, let $m$ and $n$ respectively be the larger first and second staircase orders at its endpoints. Since the two profiles have equal sum $t$ and are distinct, $m+n\ge t+1$. The componentwise union contains $(\delta_m,\delta_n)$ and hence has size at least $w(t+1)$.
* If its endpoints have the same profile, and the upper and left extensions of the union are disjoint in both components, the union size is exactly the sum of the two staircase sizes and the four auxiliary label union sizes. Since the union has size $q+1$, the four label unions have combined size $u+1$, so the edge is a baseline edge.
* Otherwise the endpoints have the same profile but some upper extension and left extension in a component intersect in the union. Suppose, for example, that the first component has order $a$ and that a cell $(i,j)$ is in both kinds of extension. Then $i+j\ge a+2$. The auxiliary partition property ensures that the union's first outer diagonal contains an upper-end prefix of length at least $i$ and a left-end suffix of length at least $j$. Together these cover all of the $a+1$ cells of this diagonal. The union therefore contains $(\delta_{a+1},\delta_b)$, and once again its combined size is at least $w(t+1)$. The argument is identical for an intersection in the second component.

Consequently, every actual edge which is not a baseline edge necessarily has a union containing a pair of staircases whose orders sum to at least $t+1$. Since $w$ is strictly increasing, and since $q+1\le w(t+1)$, all inequalities must attain equality. This proves the following characterization.

**Lemma 2.** Every nonbaseline edge satisfies

$$
q+1=w(t+1),\qquad
\text{its componentwise union is }(\delta_m,\delta_n),
\qquad m+n=t+1,\quad |m-n|\le1. \tag{4}
$$

In particular, when $q+1<w(t+1)$, the actual edges are exactly the baseline edges.

For the square family $q=k^2+h$, the equality in (4) can occur only at $h=k-1$, since $w(t+1)=k(k+1)$. For the product family $q=k(k+1)+h$, it occurs only at $h=k$, since $w(t+1)=(k+1)^2$. Thus the vertex bijections (3) preserve all actual edges once $k\ge h+2$ for the square family and once $k\ge h+1$ for the product family. Composing these consecutive graph isomorphisms proves the first two assertions of Theorem 1.

## 4. Counting the endpoint edges

Suppose $q+1=w(t+1)$, and fix a minimizing ordered pair $(m,n)$ in (4). The endpoints under consideration have $m,n\ge1$.

Removing one removable corner cell from either staircase in $(\delta_m,\delta_n)$ reduces the sum of the distinct positive row-length counts by exactly one. Every such removal therefore yields a vertex of $H(q)$. Conversely, every componentwise subdiagram of this staircase pair of combined size $q$ is obtained by one of these removals. There are exactly $m+n$ such vertices. They induce a complete graph, since any two different one-cell deletions have the original staircase pair as their union.

Of these vertices, the $m$ obtained by deleting a cell from the first staircase have profile $(m-1,n)$. Label them by the number $r$ of positions preceding the absent outer-diagonal cell, for $0\le r\le m-1$. Their auxiliary labels are

$$
((1^r),(1^{m-1-r}),\varnothing,\varnothing),
$$

where $(1^r)$ denotes the partition with $r$ parts of size one. For two such labels the combined symmetric-difference cardinality equals $2|r-r'|$. Thus the baseline edges among these vertices are precisely the $m-1$ consecutive edges of a path. Similarly, the $n$ vertices obtained by deleting one cell from the second staircase give a path with $n-1$ baseline edges. There are no baseline edges between the two groups, since their profiles are distinct.

It follows that the number of nonbaseline edges associated with this staircase pair is exactly

$$
\binom{m+n}{2}-(m-1)-(n-1). \tag{5}
$$

There can be no double-counting of edges from different minimizing staircase pairs, because an edge has a unique componentwise union. This does not require the complete subgraphs for distinct staircase pairs to have disjoint vertex sets. By Lemma 2, (5), summed over the minimizing pairs, accounts for every possible nonbaseline edge.

For the square family, at the endpoint $k=h+1$, the only minimizing pair is $(m,n)=(h+1,h+1)$. Formula (5) gives

$$
\binom{2h+2}{2}-2h=2h^2+h+1,
$$

including $h=0$. For the product family, at the endpoint $k=h\ge1$, there are exactly two minimizing pairs: $(h+1,h)$ and $(h,h+1)$. The total is

$$
2\left[\binom{2h+1}{2}-(2h-1)\right]=4h^2-2h+2.
$$

After the step $k\mapsto k+1$, all actual edges are baseline edges, which are in bijection with the original baseline edges under (3). The expressions above are therefore precisely the two required edge-count differences. The positivity of these differences proves the sharpness claims, since isomorphic finite graphs must have equal numbers of edges. This completes the proof of Theorem 1. $\square$

## 5. An auxiliary generating function (not formally verified)

This section is an additional consequence of the preceding stable structure and is not required for the proof of Theorem 1. The formulas in this section have not been formalized in Lean.

Let $B_u$ count the undirected edges in the graph of ordered quadruples of partitions having combined size $u$, where adjacency means moving a single cell, equivalently where the combined symmetric-difference cardinality is two. Set $B_u=0$ for $u\le0$, and let

$$
F(z)=\prod_{s\ge1}(1-z^s)^{-4},\qquad
R=\frac{z}{1-z},\qquad S=\frac{z^2}{1-z^2}.
$$

For $u>0$, we claim

$$
B_u=[z^{u-1}]\,F(z)(6+16R+8R^2-2S). \tag{6}
$$

To prove this, consider a quadruple of combined size $u-1$, and write $d$ for the sum of its four counts of distinct positive row lengths. A partition has exactly one more addable cell than it has distinct positive row lengths, so the quadruple has $d+4$ immediate successors. Any two distinct successors form an edge, and every edge is counted once since its componentwise intersection is its unique common predecessor of combined size $u-1$. Thus the edge count is the sum of $\binom{d+4}{2}=6+4d+\binom{d}{2}$ over all predecessors.

The bivariate generating function recording $d$ by a variable $y$ is

$$
F(z)\prod_{s\ge1}(1+(y-1)z^s)^4,
$$

since the contribution of a given row length $s$ in a given partition is $1+yz^s/(1-z^s)$. The coefficients of $y-1$ and $(y-1)^2$ are $4RF$ and $(8R^2-2S)F$, respectively. The second formula counts unordered pairs of distinct component/row-length positions: subtract the repeated-position contributions from the ordered-pair sum and divide by two. Combining the constant, linear and quadratic coefficients yields (6). All manipulations are in formal power series.

The square family has profiles $(a,b)=(k+j,k-1-j)$, giving $u=h-j(j+1)$; the product family has $(a,b)=(k+j,k-j)$, giving $u=h-j^2$. When $k$ is in the corresponding stable range, all integers $j$ with $u\ge0$ give nonnegative staircase orders. Hence

$$
e_\square(k,h)=\sum_{j\in\mathbb Z}B_{h-j(j+1)},
\qquad e_p(k,h)=\sum_{j\in\mathbb Z}B_{h-j^2}. \tag{7}
$$

Replacing $B_u$ by $[z^u]F(z)$, with negative-index coefficients interpreted as zero, gives the vertex counts. The two endpoint edge counts follow by adding back the terms computed in Section 4. For example, for the square family at $h=2$ there are two profiles of residual size $u=2$ and two of residual size $u=0$. Each residual-size-two profile contributes $B_2=40$ edges; the stable edge count is therefore 80. The endpoint has 11 additional edges, recovering 91 as in Table 1 of [1].

## 6. Correspondence with the original conjecture and formal verification

The theorem uses the original parameter ranges, including the exceptional product-family case $h=0$. Its isomorphisms preserve the ordering of the partition components and do not require an exchange of them. The graph definition and the four theorem statements agree with the original conjecture, not an altered or strengthened variant that requires a further implication to recover it.

The main Lean theorem is `Staircase.conjecture_6_1` (in `Staircase/Result.lean`). It uses Mathlib's Young diagrams, the cardinality of the finite set of distinct positive row lengths, symmetric differences of cell sets, `SimpleGraph.Iso`, and the cardinality of undirected edge sets. The separate file `Specification.lean` first spells out the graph definition directly in these terms, establishes definitional equality with the formalized graph, and derives `Specification.literal` as the conjunction of all four assertions without extra hypotheses or transfer lemmas. It additionally proves that the two differences are equalities over the integers, avoiding the ambiguity of truncated natural-number subtraction; it proves explicitly the nonisomorphism of the endpoint and first stable graph when the endpoint is admissible. No other theorem of the source paper is used as an axiom for the formal proof.

The source tree follows the mathematical proof: `Geometry.lean`, `Assembly.lean`, and `Coordinates.lean` construct the staircase coordinates and their inverse directly in Mathlib's model of Young diagrams; `Vertices.lean` implements the vertex and translation bijections; `Classification.lean` proves the union criterion; `Stability.lean` gives the universal graph isomorphisms. `Counting.lean` relates adjacency pairs to undirected edges, and `Deletions.lean` and `BlockCount.lean` establish the endpoint enumeration, with orientations and the two paths accounted for. `Arithmetic.lean` establishes the parameter identities and `Result.lean` combines all the results.

### 6.1. Machine-checking record and trust boundary

The included logs record Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib v4.24.0 (commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). The axioms reported by Lean for the main theorem and the independent specification theorems are exactly `propext`, `Classical.choice`, and `Quot.sound`; there are no user-supplied axioms, admitted proofs, dependencies on `Lean.trustCompiler`, or uses of `native_decide` in the proof. `Replay.lean` rebuilt the kernel environment from zero at trust level 0 and checked 8,739 regenerated constants, of which 438 are under the `Staircase` namespace (`evidence/replay.log`).

An independent Rust implementation of a Lean checker, Nanoda 0.4.33 [2], checked 8,739 declarations from the same main-theorem export without errors (`evidence/nanoda.log`). Two negative controls were rejected: replacement of the final proof term by the proposition itself, and removal of `Classical.choice` from the permitted axiom list (`evidence/negative_controls.log`). The supplied export was produced with lean4export [3]. These are recorded verification results, not newly performed verification runs for the English translation. They remain subject to the correctness of the checkers and export mechanism, and the integrity of the execution environment. Machine verification is not a substitute for checking the correspondence with the mathematical statement or determining priority.

### 6.2. Independent numerical cross-checks

A Python program directly enumerates partitions and compares their cellwise symmetric differences over 27 parameter inputs. An independent C++ program generates neighbors through one-cell deletions and additions, filtering by combined distinct-part counts. For both families and all integers $0\le h\le16$, it compares counts at the first admissible index, the stable threshold and the following two indices; for $h\le14$, it also compares the entire labeled edge sets. (At $h=0$, the first two product-family indices in this comparison both equal one.) The optional generating-function computations agree with an independent marked dynamic program for residual sizes up to 50, and with the 34 rows of C++ counts. These finite checks are cross-checks only; the result for all parameters follows from Sections 2–4 and the formal proof.

### 6.3. Reproduction

In the problem directory, check the original artifact manifest:

```sh
sha256sum -c SHA256SUMS
```

In an environment with `elan`, Git, Bash, and network access, install the fixed Lean 4.24.0 toolchain and Mathlib v4.24.0 dependencies, or use the matching local environment. Then run:

```sh
lake update
lake exe cache get Mathlib.Combinatorics.Young.YoungDiagram Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Data.Finite.Card Mathlib.Data.Set.Card Mathlib.Data.Nat.Sqrt Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.SymmDiff Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake env bash check.sh
python3 checks/direct.py
```

The proof-check script compiles the project into a fresh directory with warnings treated as errors, compiles `Audit.lean` and `Specification.lean`, then calls the kernel replay script. The original source archive contains no project `.olean` caches. Optionally, build the pinned lean4export version [3] with `lake build` and run the same proof-check script with the exporter specified:

```sh
LEAN4EXPORT=/path/to/lean4export/.lake/build/bin/lean4export lake env bash check.sh
```

This regenerates the main-theorem export and compares it byte-for-byte with the supplied version. The uncompressed export has 37,095,365 bytes and SHA-256 digest `53915e37f504f7c2e213ce764ad5746fc59c91b2358fa80851f3491f13c2bf89`.

For the independent kernel check and negative controls, build the pinned Nanoda version [2] with `cargo build --release --locked` in its source directory (the recorded run used Rust 1.90.0). Then return to this problem directory and run:

```sh
python3 checks/run_nanoda.py /path/to/nanoda_lib/target/release/nanoda_bin
```

For the independent counting checks, the following command uses only Python 3.10 or later with the standard library, and a C++17 compiler (`g++`):

```sh
bash checks/validate.sh
```

The detailed dependency pins, source structure, and reproduction instructions are also preserved in the accompanying original `README.md`. The original checksum manifest does not enumerate this later English companion document.

## 7. Attribution and literature-search limitations

The source paper explicitly identifies all four statements as open in Conjecture 6.1. The staircase coordinates, profile counts, and small-parameter examples already present in [1] are attributed to the source and are not represented as new contributions. The argument here instead uses a uniform coordinate translation and a classification of the componentwise unions of edges to prove the conjunction of the four exact assertions. Searches recorded in the accompanying evidence document covered the title, arXiv identifier, author, relevant English search terms, the public trureturing catalog, and GitHub. No public complete solution to the identical conjecture was identified in those searches, but the search did not cover private work, unindexed material, or unpublished manuscripts. The result is AI-assisted research, not a peer-reviewed publication, and no definitive claim of originality or priority is intended. The author of the source paper is not represented as endorsing or collaborating on this work.

## References

[1] F. B. Lyudogovskiy, *Degree Maximizers near a Staircase in the Partition Graph*, arXiv:2612.35794v1, dated 9 December 2026. [Abstract and version record](https://arxiv.org/abs/2612.35794v1); [§6, p. 6 (Conjecture 6.1)](https://arxiv.org/pdf/2612.35794v1#page=6).

[2] Nanoda, independent Lean checker in Rust, version 0.4.33, commit `7aa17cf6d5aca6a298db935f5a317076db2d1e25`. [Pinned source](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).

[3] lean4export, version 4.24.0, commit `f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd`. [Pinned source](https://github.com/leanprover/lean4export/tree/f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd).
