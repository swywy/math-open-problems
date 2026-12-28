# Exact gap numbers for T-tetromino packings in strips of widths 5, 7, 9 and 11

**Research manuscript, 27 December 2026. English edition.** AI-assisted mathematics, with a Lean 4.24.0 kernel-checked proof and separately implemented computational certificates. This manuscript has not undergone peer review; no claim of priority is made.

## Abstract

For a rectangular grid with $w$ rows and $n$ columns, let $M(w,n)$ be the minimum number of cells left uncovered by a packing of T-tetrominoes. We determine $M(w,n)$ exactly for $w=5,7,9,11$ and every positive integer $n$. For the respective periods $p=5,7,17,35$, the error $M(w,n)-\lfloor n/p\rfloor$ is eventually periodic with least period $p$, and the least starting indices are $16,11,28,23$, respectively. The four upper bounds conjectured by Hochberg are attained and hence sharp. The proof employs a finite-state transfer recurrence; exact translation identities of its entire frontier vectors, rather than empirical repetition of the scalar gap numbers, imply the infinite families of equalities. We also describe an independent formalisation in Lean in which the numerical certificates are checked by kernel reduction.

## 1. Problem and statements

Write $R_{w,n}=\{0,\ldots,n-1\}\times\{0,\ldots,w-1\}$. A T-tetromino is a grid cell (its centre) together with exactly three of its four edge-neighbours. Thus its rotations give four orientations. A packing is a collection of such sets of four cells contained in $R_{w,n}$, pairwise disjoint. The gap is the number of uncovered cells, so that

$$
M(w,n) = \min\{wn-4|P| : P\text{ is a packing in }R_{w,n}\}.
$$

We include the natural boundary convention $M(w,0)=0$. Equivalently, one may complete a packing to a tiling using monominoes and minimise the number of monominoes. In particular, $0\le M(w,n)\le wn$ and $M(w,n)\equiv wn\pmod 4$.

Robert Hochberg [1] establishes the relevant asymptotic slopes and bounded errors, and, after Theorems 4 and 5, proposes four upper bounds for the errors associated to widths 5, 7, 9 and 11. Section 5.1 of [1] explicitly asks for the exact error functions. We answer all four fixed-width questions. References to the question and its motivating estimates appear on pp. 5, 10 and 15 of the arXiv v2 preprint of [1].

### Theorem 1 (exact gap numbers and sharp bounds)

For each of the widths listed below, choose the corresponding integers $p,k$ and define

$$
e_w(n)=M(w,n)-\left\lfloor\frac{n}{p}\right\rfloor.
$$

Then all values of $M(w,n)$ are given by the initial and periodic arrays following the table. The least positive eventual period of $e_w$ is $p$, and $k$ is the least index at which that period starts. On the indicated range the upper bound is optimal, with the indicated first equality.

| $w$ | $p$ | $k$ | Sharp upper bound for $e_w(n)$ | Range | First equality |
|---:|---:|---:|---:|---|---:|
| 5 | 5 | 16 | 4 | $n>15$ | 19 |
| 7 | 7 | 11 | 4 | $n>10$ | 11 |
| 9 | 17 | 28 | 6 | $n\ge 2$ | 14 |
| 11 | 35 | 23 | 7 | $n>1$ | 29 |

Here every initial array is indexed by $n=1,\ldots,k-1$. Every periodic array is indexed by the nonnegative residue $n\bmod p=0,\ldots,p-1$ and applies for all $n\ge k$; the first entry represents residue zero.

```text
w=5   initial:   5 2 3 4 4 1 2 3 4 0 1 2 3 4 4
      periodic:  0 1 2 3 4

w=7   initial:   7 2 5 4 3 2 4 3 2 5
      periodic:  0 3 2 1 4 3 2

w=9   initial:   9 2 3 4 5 2 3 4 5 2 3 4 5 6 3 4 4 1 6 3 4 5 6 3 4 5 6
      periodic:  4 5 2 3 4 5 2 3 4 5 2 3 4 5 6 3 4

w=11  initial:   11 2 5 4 3 2 5 4 3 6 5 4 3 6 5 4 3 6 5 4 3 2
      periodic:  4 3 6 5 4 3 6 5 4 3 6 5 4 3 6 5 4 3 6 5 4 3 6 5 4 3 6 5 4 7 6 5 4 7 6
```

### Corollary 2 (compact arithmetic formula)

For $n\ge1$, put

$$
a=\frac{wp-1}{4},\qquad d=c+((an-c)\bmod p).
$$

The remainder in this expression belongs to $\{0,\ldots,p-1\}$, even when its dividend is negative. Then

$$
\boxed{M(w,n)=\frac{n+4d}{p}+4t(n).}
$$

The parameters and all nonzero values of the correction $t$ are as follows; at other arguments $t(n)=0$.

| $w$ | $p$ | $a$ | $c$ | Nonzero corrections $t(n)$ |
|---:|---:|---:|---:|---|
| 5 | 5 | 6 | 0 | $t(1)=t(5)=t(15)=1$ |
| 7 | 7 | 12 | 0 | $t(1)=t(3)=t(7)=t(10)=1$ |
| 9 | 17 | 38 | 6 | $t(18)=-1$; $t(1)=t(19)=t(23)=t(27)=1$ |
| 11 | 35 | 96 | 20 | $t(2)=t(6)=t(22)=-1$; $t(1)=2$ |

Since $4a=wp-1$ and $d\equiv an\pmod p$, the numerator $n+4d$ is divisible by $p$. Aside from the listed exceptions, the gap is the smallest integer $g$ satisfying both $g\equiv wn\pmod 4$ and $pg-n\ge4c$. Indeed, writing $d=(pg-n)/4$ converts these conditions into $d\equiv an\pmod p$, $d\ge c$, and the stated $d$ is the least such integer. In particular, the exceptions yield $M(9,18)=2$ and $M(11,22)=2$.

## 2. Exact transfer recurrence

Number the cells in column-major order, from top to bottom within each column and from left to right between columns. For any placement, its first cell is its earliest cell in this order. Once the first cell $(x,y)$ is fixed, the four orientations are described by the following relative offsets:

| Orientation | Offsets relative to $(x,y)$ | Vertical condition |
|---|---|---|
| $v$ | $(0,0),(0,1),(0,2),(1,1)$ | $y+2<w$ |
| $u$ | $(0,0),(1,0),(2,0),(1,-1)$ | $0<y$ |
| $dn$ | $(0,0),(1,0),(2,0),(1,1)$ | $y+1<w$ |
| $r$ | $(0,0),(1,-1),(1,0),(1,1)$ | $0<y, y+1<w$ |

The list follows directly by omitting one of the four neighbours of a centre. In particular, reflecting a T-tetromino produces no additional orientation.

### Lemma 3 (complete profile state)

Scan a strip of height $w$, completing one cell at a time. At the earliest open cell, place any T-tetromino with that first cell provided it fits vertically and meets no previously occupied cell, or place a monomino. An already occupied cell requires no placement. After completing $j$ columns the only data needed for further extensions are a mask $s\in\{0,1\}^{2w}$ of the occupied cells of the next two columns.

*Proof.* Every placement has width at most three columns. A tile whose first cell is in a completed column can occupy only cells in the following two columns; cells further to the right have not been occupied. The completed columns need no further information for collision testing. Conversely, the restriction to the earliest open cell loses no possible tiling by T-tetrominoes and monominoes: in any such tiling the tile covering this cell cannot have already been placed, and if that tile had an earlier first cell, it would have been placed at that earlier scan step. Thus it either is a monomino or is one of the four legal orientations in the table. Induction over the scanning order establishes a bijective correspondence between complete tilings and scan paths. Completed paths whose terminal mask is zero represent precisely tilings within the prescribed rectangle. Temporary protrusions beyond its right edge are allowed during the scan, but the zero terminal mask rules them out. ∎

Let $D_j(s)$ be the minimum total number of monominoes used in a legal scan path that completes $j$ columns and has mask $s$ (with $+\infty$ if no such path exists). Set $D_0(0)=0$, $D_0(s)=+\infty$ for $s\ne0$. For masks $s,u$, let $b(s,u)$ denote the minimum number of additional monominoes required to complete a column, starting from $s$ and resulting in $u$, with $+\infty$ if the transition is impossible. The value is independent of the absolute column index, by horizontal translation of placements. By Lemma 3,

$$
D_{j+1}(u)=\min_s\bigl(D_j(s)+b(s,u)\bigr),\qquad M(w,j)=D_j(0). \tag{1}
$$

This recurrence does not assume the existence of any periodicity.

### Lemma 4 (computable one-column update)

The following recursion computes the operation $F:D_j\mapsto D_{j+1}$ of (1) exactly. Masks use the lowest $w$ bits for the column being filled, and the following $2w$ bits for its two successors. Each complete column is dropped by shifting the mask right by $w$ bits.

```text
F(D):
    initialise Dnew[u] = infinity for all 2^(2w) masks u
    for each s with D[s] finite:
        expand(s, D[s])
    return Dnew

expand(m, cost):
    if all w low bits of m are set:
        u := m >> w
        Dnew[u] := min(Dnew[u], cost)
        return
    y := index of the least unset bit in the low column
    for each of the four allowed orientations anchored at (0,y):
        if the orientation satisfies the vertical condition
           and none of its mask bits are set in m:
            expand(m OR orientation_mask, cost)
    expand(m OR (1 << y), cost+1)
```

*Proof.* Each recursive call sets an unoccupied earliest cell in the current column; thus each branch terminates after at most $w$ placements. Its choices are exactly those enumerated in Lemma 3. Each leaf represents a completed column and records its resulting profile and monomino count, including the incoming cost. Taking the minimum over all leaves and all finite initial states is precisely (1). ∎

## 3. A finite certificate for the infinite conclusion

For vectors indexed by masks, write $D+c$ for the componentwise translate by a constant $c$, with $+\infty+c=+\infty$.

### Lemma 5 (translation identity)

If $D_{L+p}=D_L+c$ for some $L,p,c$, where equality holds at every reachable and unreachable profile, then for every $j\ge L$,

$$
D_{j+p}=D_j+c,\qquad M(w,j+p)=M(w,j)+c.
$$

*Proof.* Formula (1) gives $F(D+c)=F(D)+c$, with the stated convention for infinity. Applying $F$ repeatedly proves the vector identity by induction. The scalar identity follows by reading the zero mask. ∎

### Finite certificate

For each of the four widths, execute (1) from $D_0$ to $D_{L+p}$. The attached implementation `check/columns.cpp` independently enumerates the transitions in Lemma 4; it compares the two vectors component by component (not merely the finite minima). It gives the following exact identities, with $c=1$.

| $w$ | $L$ | $L+p$ | All coordinates $4^w$ | Finite at both ends | Infinite at both ends |
|---:|---:|---:|---:|---:|---:|
| 5 | 19 | 24 | 1,024 | 82 | 942 |
| 7 | 25 | 32 | 16,384 | 568 | 15,816 |
| 9 | 34 | 51 | 262,144 | 3,880 | 258,264 |
| 11 | 52 | 87 | 4,194,304 | 26,405 | 4,167,899 |

Specifically, each finite entry of $D_{L+p}$ is one greater than the corresponding entry of $D_L$, and both vectors have identical support. The comparison includes every unreachable coordinate. The exact assertions in the code and the accompanying `logs/columns.log` provide reproducible certificates. A second implementation and a Lean kernel-checked proof are described in Sections 4 and 5 below.

*Proof of Theorem 1.* Lemma 5 gives $M(w,j+p)=M(w,j)+1$ for $j\ge L$. Since $\lfloor(j+p)/p\rfloor=\lfloor j/p\rfloor+1$, this implies $e_w(j+p)=e_w(j)$ for $j\ge L$. The finite certificate also checks every scalar equality $M(w,j+p)=M(w,j)+1$ for $k\le j<L$, and explicitly checks that $M(w,k-1+p)\ne M(w,k-1)+1$. Hence the period $p$ holds from $k$ and cannot hold from any earlier starting index. Computing $D_j(0)$ on the initial range and one full period (all required indices are at most $L+p$), then subtracting $\lfloor j/p\rfloor$, gives the arrays of Theorem 1. They are included in the actual output `logs/formula.log`.

The periodic arrays also have a unique maximum within their period, except the array for width 11, whose two occurrences of the maximum are at residues 29 and 33. For widths 5, 7 and 9, a nonzero cyclic shift preserving the array would move its unique maximum to a distinct location, a contradiction. For width 11, a cyclic shift preserving the array must preserve the set $\{29,33\}\subset\mathbb Z/35\mathbb Z$; a nonzero shift would interchange these residues and would have to equal both (4) and $-4$ modulo 35, which is impossible. Every eventual period of $e_w$ induces a cyclic symmetry of the periodic array, since sufficiently large indices attain all residues modulo $p$. It follows that each positive eventual period is a multiple of $p$, establishing minimality. The code also checks this property directly by testing every nontrivial cyclic shift.

Finally, inspecting the finite initial segment restricted to the stated range and the full periodic array proves the four bounds. The equalities are attained first at the indicated indices: $M(5,19)=7$, $M(7,11)=5$, $M(9,14)=6$, and $M(11,29)=7$. Thus none of the four constants can be reduced. In particular the bounds hold via the existence of actual packings, not just as bounds on an abstract recurrence. ∎

*Proof of Corollary 2.* Let $B(n)=(n+4d)/p$ be the uncorrected formula. As $d$ depends on $n\bmod p$, we have $B(n+p)=B(n)+1$. Every nonzero correction in the table lies at an index smaller than $k$. Consequently, the corrected formula has the same linear-periodic recurrence as $M(w,n)$ for $n\ge k$. Comparing the initial values $n=1,\ldots,k-1$ and one full period with the arrays of Theorem 1 proves the identity for all positive $n$. The comparisons are carried out in `check/formula.py` and, independently, by the theorems `Strip.formula5`, `Strip.formula7`, `Strip.formula9`, `Strip.formula11`, and `Strip.allCompact` in the Lean code. ∎

## 4. Independent maximisation recurrence

The second numerical checker, `check/cells.cpp`, is independent of the column-recursion implementation. It enumerates geometric placements by taking a centre and three of its four edge-neighbours, sorting the resulting cells, and keeping placements whose first cell is in column zero. It then scans individual cells, retaining the maximum number of T-tetrominoes for each frontier rather than minimising monominoes.

For clarity, at scanning time $t$ the binary mask $m$ represents occupancy in the ensuing positions. For each reachable $m$ with score $v$, skipping the current cell produces $m\gg1$ with score $v$. This either advances past an occupied cell or leaves it uncovered. If the current cell is unoccupied, each legal orientation anchored there whose bits are disjoint from $m$ also produces $(m\mathbin{\mathrm{OR}}\text{orientation})\gg1$ with score $v+1$. For each resulting mask take the maximum score and preserve an unreachable sentinel for states that cannot occur. The proof of completeness is the same earliest-cell argument as in Lemma 3. The empty frontier after $wn$ steps yields the maximum number $C(w,n)$ of tiles and hence $M(w,n)=wn-4C(w,n)$.

The full score vectors at column boundaries satisfy an exact translation by $a=(wp-1)/4$ between $L$ and $L+p$, with unreachable positions preserved. This equality is checked at all $4^w$ coordinates for each width, giving the same respective finite support sizes as the minimisation recurrence. It implies a gap translation by $wp-4a=1$. The two programs agree on all 198 scalar rows checked, including four empty rectangles. The Python audit independently tests the compact formula against both sets of rows, the periods, their least starting indices, and the sharp constants and first equality indices. The source code computes the complete frontier vectors from scratch; it does not assume the reported scalar answers or use output from one implementation as input to the other.

## 5. Formal proof in Lean 4.24.0

The formal proof uses the bundled Lean standard library, without Mathlib. Its state representation and implementation of the recurrence differ from those in the independent C++ checkers and do not read their output or the Python tables.

### 5.1. Geometric packing specification

In `lean/Geometry.lean` a tile is specified by its least cell number $t=xw+y$ and one of the four orientations from Section 2. The predicate `Packing w n P` requires vertical validity for every tile, no repeated entry in the flattened list of occupied cells, and all occupied cells to have indices smaller than $wn$. The list of tiles is not required to be in scan order. The exactness predicate is:

```lean
def Exact (h n g : Nat) : Prop :=
  (∃ P, Packing h n P ∧ 4*P.length + g = h*n) ∧
  (∀ P, Packing h n P → 4*P.length + g ≤ h*n)
```

This states both attainability of the deficit $g$ and maximality of the number of covered cells. Thus it is equivalent to $M(h,n)=g$ under the geometric definition of Section 1, avoiding truncated natural-number subtraction. The theorem `occ_length` establishes that flattening a tile list gives exactly four entries per tile. The predicate `Past h t P` describes a partial packing whose tile first cells are smaller than $t$, again with legal rows and no overlap but with no right boundary imposed. The theorem `split_past` shows that an unordered partial packing at time $t+1$ either already belonged to time $t$ or admits extraction of a single tile with first cell $t$, the remaining partial packing having a legal extension by that tile.

### 5.2. Frontier encoding and transition

The theorem `Past.bound` establishes that no already placed tile occupies an index at least $t+2h$. For each $j=t,\ldots,t+h-1$, let $d(j)\in\{0,1,2\}$ count the occupied indices among $j,j+h$. Encode these digits by

$$
m=\sum_{j=t}^{t+h-1} d(j)3^{j\bmod h}\quad (0\le m<3^h).
$$

For $j>t$, if $j+h$ is occupied, then so is $j$ (`Past.nogap`, proved by exhausting the four tile orientations). At $j=t$ the only ambiguous case is one occupied slot. Add a Boolean flag, true precisely when $t$ is empty and $t+h$ occupied. The pair consisting of $m$ and this flag determines the complete occupancy of all unscanned cells.

The modules `Ternary` and `Geometry` establish the digit identities and geometric frontier properties. The local transition lemmas `idle_iff`, `permit_iff`, `advance_pos` and `advance_flag` in `Moves` relate the encoded operations to skipping a cell or extending a partial packing by a legal tile. A state with mask encoding $m$ in score layer $q$ is identified by index $m+q3^h$; `Stripes` and `Packed` represent sets of such indices using bit sets of natural numbers, keeping separate integers `main` and `rare` for the two flag values. Bitwise intersections, unions and shifts implement many transitions simultaneously. The lemma `raw_iff` verifies equivalence of this packed computation and the corresponding state-by-state operations.

### 5.3. Normalisation and the soundness/coverage invariant

Put $a=(hp-1)/4$ and $z(t)=\lfloor ta/(hp)\rfloor$. The score layer $q$ represents a partial packing with $z(t)+q-2$ tiles (formally $z(t)+q=|P|+2$). The invariant `Inv h t z A` asserts:

1. **Soundness:** every retained state has a genuine partial packing with the corresponding frontier and flag attaining its score.
2. **Coverage:** every genuine partial packing has a retained state with its own frontier and flag whose score is at least its number of tiles.

The starting board corresponds to the empty packing with score layer 2. Lemma `raw_inv` shows preservation of the two properties under a single unnormalised cell step. Because future extension possibilities depend only on the frontier, a larger score at the same frontier dominates a smaller score.

Whenever $z(t+1)=z(t)+1$, the lowest layer $q=0$ is discarded in the normalisation. The computation `safe` tests, bit by bit, that each state in that layer also has a state in layer 1 with the same frontier and flag; only when this test succeeds does `inv_lower` justify the deletion and renormalisation. The possible score layers are bounded to nine, with explicit tests rather than silent truncation. The cumulative Boolean flag `ok` records every capacity, deletion and optimum-value check. Once a check fails, later flags remain false.

A complete packing within a rectangle corresponds to an empty frontier at time $hn$; the lemma `past_pack` proves this correspondence. The computation `reads` checks that the advertised layer at empty frontier is occupied and that no higher score layer at empty frontier is occupied. Using both halves of `Inv`, `inv_exact` then constructs a packing attaining the advertised gap and proves the upper bound on the size of every packing.

### 5.4. Infinitely many verified lengths from finite certificates

The parameters and candidate arrays are specified in `Rules.lean`. The module `Stream` defines `next` as one complete column transition together with an optimum-value test; a stream log records the entire normalised state and the Boolean flag. In particular, `Rule.stream_exact` proves that if a log at column $n$ has flag true, the candidate gap at that column satisfies the original geometric `Exact` predicate.

The identity $hp=4a+1$ gives $z(t+hp)=z(t)+a$. After the threshold $k$, the candidate gap has period $p$ up to addition of one. Therefore the normalised checking operation repeats every $p$ columns. This alone does not establish that the state itself returns to its previous value. The modules `Small` and `Eleven` perform the finite checks listed in Section 3 at the same pairs of endpoints $L,L+p$, verifying equality of the **entire normalised log** together with the validity of its accumulated flag at $L+p$. For width 11 the computation is performed in 19 checked blocks to make kernel evaluation tractable. The file `Hints.lean` generates candidate natural-number literals only; every connecting equality is verified anew by the kernel, not assumed.

The general theorem `Rule.stream_period` extends the full-log equality by induction to every later position. The theorem `ok_earlier` propagates a true validity flag backwards to all previous positions. The theorem `Rule.certify` then combines these facts: every position of the stream has a true flag, so each length has an exact geometric packing optimum. This proves the all-length result even though the actual checks involve only finitely many stream positions. The log equality is distinct from the C++ minimisation-vector equality and is established by an independent Lean computation.

The module `Consequences` proves the sharp bounds, the first equality indices, the least eventual periods and least onset indices, and the compact formula by finite array checks. Its nonnegative-integer version of Corollary 2 computes the ordinary remainder value with $r=n\bmod p$ as $(r+4(c+((ar+p-c)\bmod p)))/p$; the hypotheses $c<p$ hold in all four cases. Repeated positive and negative correction entries account for the signed corrections in the manuscript, and the boundary value $n=0$ is treated separately.

### 5.5. Final declarations and verification record

The final declarations in `lean/Combined.lean` are:

| Declaration | Content |
|---|---|
| `Strip.allFour` | All exact gap values for the four widths and every natural length |
| `Strip.allCompact` | Exact gap values in the compact arithmetic form |
| `Strip.periods` | Minimal eventual periods and earliest onset indices for all four errors |
| `Strip.bounds` | Sharp bounds and the first equality in each original conjecture range |
| `Strip.hochberg` | Actual packings satisfying all four upper bounds in their original ranges |

The numeric certificate equalities use `decide +kernel`; this development does not invoke `native_decide`, admit a `sorry`, introduce a new axiom, or take a compiler-evaluated Boolean as proof. As recorded in `logs/lean.log`, the proof modules compiled with Lean 4.24.0 and 13 modules (711 declarations including generated entries) were replayed in a fresh `Std` environment with `Lean.Environment.replay`; the candidate-literal generation module `Hints` was not imported in that target environment. Four generated unsafe/partial helper declarations were omitted by the replay procedure. The axiom audit records the following recursive dependencies:

- `Strip.allFour`, `Strip.allCompact` and `Strip.hochberg`: `propext`, `Classical.choice`, `Quot.sound`.
- `Strip.periods` and `Strip.bounds`: `propext`, `Quot.sound`.

The replay uses Lean's kernel, not an independently implemented kernel. Trust still extends to the logical foundation and kernel implementation, the integrity of its executable and execution environment, and the correspondence between the mathematical problem and the formal specification. This is kernel verification, not human peer review.

## 6. Reproducibility

Run the following commands from the root of this problem's directory (on a system with Bash, a C++17 compiler compatible with the supplied source, Python 3.10 or later and, for the formal proof, official Lean 4.24.0):

```bash
sha256sum -c SHA256SUMS
bash check/run.sh
bash lean/run.sh
```

The first line checks integrity of the original archived files, not mathematical correctness. The second command rebuilds the two independent numerical checkers and executes their complete vector comparisons, checks agreement of all 198 scalar rows, and runs the Python formula audit. The third recompiles all Lean source modules, then replays proof modules and checks target declarations and their axiom dependencies. The supplied scripts regenerate log files and build artefacts; for both archival preservation and comparison with the original logs, execute them in a copy of the problem directory. Do not run Python with optimisation mode enabled, since the numerical audit uses assertions. A single value of the arithmetic expression may be computed using, for example, `python3 check/formula.py 11 1000000`. The output is a calculation of the formula, not a new proof.

The full files `logs/columns.log`, `logs/cells.log`, `logs/formula.log` and `logs/lean.log` contain the recorded verification runs; the numerical checkers do not import the Lean proof, and the Lean proof does not consume their output. The original Chinese report and formalisation guide are retained in the archive.

## 7. Scope, literature and provenance

This result concerns fixed width and growing length. It resolves the four explicit questions about exact errors and the corresponding upper bounds in [1]. It does **not** establish Hochberg's general gap-cap conjecture $G=5$ for the regime in which both dimensions grow. Grahl [2] treats square regions, whereas Torres and Vallejo [3] treat the two-dimensionally growing regime and obtain $5\le G\le6$. No assertion about the general gap cap or any unsettled finite rectangle beyond the four stated widths follows from the present argument.

The literature and public AI-generated proof indexes accessible on 27 December 2026 were searched for these four fixed-width problems. No complete equivalent results were located in that search, but inaccessible, differently indexed or unpublished work cannot be excluded. The screening record, including related results and the precise bounds of that search, is retained in `notes/screening.md`. The work is AI-assisted; no endorsement by the original problem authors or any institution is implied. No claim of independent priority or peer-reviewed status is made.

## References

1. Robert Hochberg, [*The gap number of the T-tetromino*](https://doi.org/10.1016/j.disc.2014.09.001), Discrete Mathematics **338** (2015), 130–138. See also [arXiv:1403.6730v2](https://arxiv.org/pdf/1403.6730v2), particularly §5.1.
2. Grahl, work on T-tetromino packings of squares, 2018, [arXiv:1807.09201](https://arxiv.org/abs/1807.09201).
3. Torres and Vallejo, Science and Engineering Journal, **17**(1) (2024), 128–133, [article](https://scienggj.org/2024-128/), Theorem 8 and accompanying discussion.
