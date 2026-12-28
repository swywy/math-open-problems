# An exact edge-difference sum for every finite tree

**AI-assisted research manuscript, 27 December 2026.** English presentation of the accompanying Chinese proof. This research was carried out using GPT-6.3 Astra in Codex Cloud. It has not undergone peer review; no claim of priority is made.

## Abstract

Let $T$ be a finite tree on $n$ vertices. We construct a bijection from its vertex set to $\{1,\ldots,n\}$ for which the sum of the absolute differences of labels across the edges is exactly $\binom n2$. This answers the sum-existence intermediate proposition in Section 7 of Meiping Xu's 2026 paper [1]. We reduce the problem to weighted position sums on the two color classes, use arithmetic-progression-weighted permutations to align residues, and translate a block to obtain exact equality. In exceptional cases we correct the discrepancy by exchanging selected boundary vertices and leaves. An accompanying Lean formalization includes a literal statement independent of project-specific definitions, with recorded verification by Lean and Nanoda.

**Keywords:** trees; vertex labeling; edge-difference sum; linear arrangement; weighted permutations; modular arithmetic; formal verification.

## 1. Statement and scope

For a finite tree $T=(V,E)$ of order $n$, and a bijection $\sigma:V\to\{1,\ldots,n\}$, define

$$S(\sigma)=\sum_{\{u,v\}\in E}|\sigma(u)-\sigma(v)|.$$

Every undirected edge is counted exactly once.

**Theorem 1.** Every finite tree $T$ of order $n\ge1$ admits such a bijection with

$$S(\sigma)=\binom n2=\frac{n(n-1)}2.$$

The theorem answers the open problem entitled “Sum-existence intermediate proposition” in [1, Section 7, p. 14]. A lower bound for the maximum over all labelings does not by itself imply that a labeling attains this particular integer. The theorem imposes no distinctness condition on the edge differences and therefore does **not** resolve the graceful tree conjecture.

For $n=1$, label the unique vertex $1$. The remainder of the proof assumes $n\ge2$.

## 2. Bipartite arrangements and block exchanges

Write the bipartition as $X\sqcup Y$, where $|X|=A+1,\ |Y|=B+1,\ n=A+B+2$. For $i\in X$ and $j\in Y$ define

$$x_i=\deg(i)-1,\qquad y_j=\deg(j)-1.$$

The degree sum on either side is $n-1$, since each edge meets each color class once. Therefore

$$\sum_i x_i=B,\qquad \sum_j y_j=A.$$

Weights are nonnegative integers, and weight zero is equivalent to being a leaf. Write $\tau(r)=r(r-1)/2$. All integer intervals include their endpoints.

Arrange $X$ first, $Y$ second. Assign distinct internal positions $p_i\in[0,A]$ to $X$ and $q_j\in[0,B]$ to $Y$, giving actual labels $p_i+1$ and $A+2+q_j$, respectively. Put

$$P=\sum_i p_i x_i,\qquad Q=\sum_j q_j y_j.$$

An edge from $i$ to $j$ has length $A+1+q_j-p_i$. Grouping terms by vertices yields

$$
\begin{aligned}
S&=(A+1)(n-1)+\sum_jq_j(1+y_j)-\sum_i p_i(1+x_i)\\
&=(A+1)(n-1)+\tau(B+1)-\tau(A+1)+Q-P\\
&=\tau(n)+Q-P. \tag{1}
\end{aligned}
$$

Thus it suffices to attain $P=Q$. After positive weights are assigned distinct positions, zero weights can fill the remaining positions.

We also use a block exchange. Let $U$ comprise the last $k$ vertices of $X$, $W$ the first $\ell$ vertices of $Y$, and $X_0,Y_0$ the remaining vertices. Replace the order $(X_0,U,W,Y_0)$ by $(X_0,W,U,Y_0)$, preserving internal order. Let $D_U,D_W$ be the sums of vertex degrees in the two blocks, and $J$ the sum of the new lengths of the edges joining the blocks. Computing signed lengths in the original orientation, $U$ moves right by $\ell$, $W$ left by $k$, and precisely the edges between the two blocks now have negative signed length. Correcting these signs gives

$$S'=\tau(n)+Q-P-\ell D_U-kD_W+2J. \tag{2}$$

*Lean correspondence:* Xu.Rows.edges_oriented, Xu.Rows.length_identity, Xu.Rows.by_exchange.

## 3. A modular weighted-permutation lemma

The following cyclic-group result is also a consequence of the long-sequence theorem of Grynkiewicz, Philipp and Ponomarenko [3, Theorem 1.1]. We give the self-contained argument used for formalization.

**Lemma 2.** Let $m\ge1$, and let $w_1,\ldots,w_r$ be nonnegative integers with $r>m$, allowing repetitions. Given a nonnegative integer offset $c$ and an integer target $b$, there is a bijective assignment of positions $0,\ldots,r-1$ to the weights such that

$$ c+\sum_i p_iw_i\equiv b\pmod m $$

if and only if, for every divisor $d\mid m$ such that all weights are congruent to $a\pmod d$, one has $c+\tau(r)a\equiv b\pmod d$.

*Proof.* Necessity follows from $\sum_i p_i=\tau(r)$. For sufficiency use strong induction on $r$, allowing all moduli less than $r$. If all entries are congruent modulo $m$, any permutation works.

Call deletion of $w_e$ admissible if for every $d\mid m$, whenever the remaining entries are in one residue class modulo $d$, the deleted entry belongs to that class. Assign the deleted entry position $r-1$, replacing the offset by $c+(r-1)w_e$. The compatibility conditions for the shortened sequence follow from those for the original, since $\tau(r)=\tau(r-1)+r-1$.

If $r>m+1$, two entries are congruent modulo $m$. Delete either of them: this is admissible, and the shortened sequence has more than $m$ entries, so induction applies.

If $r=m+1$, put $H=\sum_iw_i$. Seek an admissible deletion with $w_e\not\equiv H\pmod m$. If no entry is congruent to $H$, delete one of a repeated residue pair. Otherwise delete an entry not congruent to $H$ modulo $m$, which exists since the sequence is not constant modulo $m$. If the remaining $m$ entries are congruent to $a\pmod d$ for $d\mid m$, their sum is zero modulo $d$, hence $w_e\equiv H\pmod d$; the retained entry congruent to $H\pmod m$ gives $H\equiv a\pmod d$. Thus the deletion is admissible.

Set $g=\gcd(m,H-w_e)<m$. By induction, the remaining $m$ entries may be assigned positions $0,\ldots,m-1$ to match the target modulo $g$, with the modified offset. Simultaneously replace these positions by $(p_i+z)\bmod m$. The change in weighted sum modulo $m$ is $z(H-w_e)$; its attainable residues are exactly the multiples of $g$ modulo $m$. Choose $z$ to match the target modulo $m$, keeping the last position $m$ fixed. $\square$

*Lean correspondence:* Xu.choose_cut, Xu.Compatible.peel, Xu.rotate_step, Xu.arrange_long.

## 4. Scaling, zero padding, and translation

**Corollary 3 (scaling).** Let $a=\min_i w_i$ and $D=\gcd(m,w_1-a,\ldots,w_r-a)$. If $r>m/D$, then the residues modulo $m$ attained by $\sum_i p_iw_i$, with positions $0,\ldots,r-1$ assigned bijectively, are exactly those congruent to $\tau(r)a\pmod D$.

Indeed, writing $w_i=a+Dz_i$ gives

$$\sum_i p_iw_i=\tau(r)a+D\sum_i p_i z_i.$$

Some $z_i=0$, and $\gcd(m/D,z_1,\ldots,z_r)=1$. Thus the compatibility condition in Lemma 2 for modulus $m/D$ holds for every target: the only divisor on which all $z_i$ agree is $1$. Subtract the constant term and divide by $D$. An additional offset can likewise be subtracted from the target.

**Corollary 4 (zero padding).** For $t$ weights $w_j$, if $M\ge\max(t,m)$, there exist distinct positions $q_j\in[0,M]$ satisfying

$$\sum_j q_jw_j\equiv b\pmod m
\quad\Longleftrightarrow\quad
\gcd(m,w_1,\ldots,w_t)\mid b. \tag{3}$$

This follows by padding with zeros to length $M+1$, using Lemma 2 or Corollary 3, and discarding the added zeros. In particular zero residue is always attainable.

**Lemma 5 (forward and reverse bounds).** Let $t$ weights, all at least $h\ge0$, have total $A$, with distinct positions $q_j\in[0,M]$. Put $Q=\sum_jq_jw_j$, $Q^*=MA-Q$. Then

$$ h\tau(t)\le\min(Q,Q^*)\le\max(Q,Q^*)\le MA-h\tau(t).$$

To see this, list the distinct nonnegative positions in increasing order: position number $i$ is at least $i-1$. The same is true of the reversed positions $M-q_j$, yielding both bounds.

**Lemma 6 (translation).** Suppose $A>0$, $Q\equiv N\pmod A$, and

$$Q+LA\le N,\qquad N+MA\le Q+BA.$$

Then the shift $\delta=(N-Q)/A$ translates all positions in $[0,M]$ into $[L,B]$ and makes the new weighted sum $N$. Indeed $\delta$ is integral with $L\le\delta\le B-M$, and the sum changes by $\delta A$.

*Lean correspondence:* Xu.Spacing.arrange, Xu.padded, Xu.mom_cap, Xu.slide.

## 5. Case I: both color classes contain leaves

Discard the zero weights temporarily. Let $s,t$ be the numbers of positive $x$- and $y$-weights respectively, interchanging the sides if needed so that $s\ge t$. Each side has a zero, hence $t\le s\le A=\sum_jy_j$ and $B=\sum_ix_i\ge s$.

**Lemma 7.** Under these assumptions there are distinct positions for the $x_i$ in $[0,A]$ and distinct positions for the $y_j$ in $[1,B]$ for which $P=Q$.

*Proof.* Induct on $t$. If $t=0$, then $A=0$ forces $s=0$. Otherwise choose a minimum $y$-weight $v>0$ and put $A'=A-v$.

Suppose a nonempty set $U$ of first-side weights, of total $u=\sum_{i\in U}x_i$, can be given distinct local positions $r_i\in[1,v]$ satisfying

$$\sum_{i\in U}r_ix_i=vz,\qquad t-1\le s-|U|\le A'. \tag{4}$$

Here $z$ is integral, with $1\le z\le u$. Delete $U$ and the chosen $y$-weight, and apply induction to the remaining weights, of totals $B-u$ and $A'$. Keep the first-side positions and assign the deleted weights positions $A'+r_i$. Shift the existing second-side positions by $u$ and assign the removed $y$-weight position $z$. The first-side added positions exceed $A'$; the shifted second-side positions exceed $u$. Hence the positions are distinct and lie in the desired intervals. Both weighted sums increase by $A'u+vz$.

If $s\le A'+1$, take $U$ to be a singleton at local position $v$, giving $z=u$ and (4). Otherwise $s>A'+1$ and $v\ge2$, since $s\le A'+v$.

Suppose $t\ge2$ and $s<A$. Then $A'\ge2(t-1)\ge t$. Set $k=s-A'+1$, so $3\le k\le\min(s,v)$. Choose any $k$ first-side weights. By Corollary 4 assign them distinct positions in $[0,v]$ giving sum zero modulo $v$. Discard the entry at position zero if one exists. The resulting $U$ has $k$ or $k-1$ members, so $s-|U|$ equals $A'-1$ or $A'$; both satisfy (4). The two remaining endpoint cases are as follows.

**One second-side positive weight.** If $t=1$, then $v=A$ and $s\ge2$ in the remaining case. Use Corollary 4 to assign first-side positions in $[0,A]$ with $A\mid P$. Some positive weight must occupy a nonzero position, so $0<P\le AB$. Give the unique second-side weight $A$ position $P/A\in[1,B]$.

**Exactly one empty first-side position.** Suppose $t\ge2,\ s=A$, so $A\ge2t$. Let $g=\gcd(x_1,\ldots,x_s)>0$. Give the second-side positive weights positions $g,2g,\ldots,tg$ in any order. Write $Q_0$ for the resulting sum and $Q_0^*=tgA-Q_0$ for its reversal in $[0,tg]$. Since each $y_j\ge2$, Lemma 5 applied after dividing the positions by $g$ gives

$$\max(Q_0,Q_0^*)\le g(tA-2\tau(t))\le g\tau(A). \tag{5}$$

For the last inequality write $A=2t+r$, $r\ge0$; then

$$2(\tau(A)-tA+2\tau(t))=2t(t-2)+2tr+r(r-1)\ge0.$$

Since $\gcd(A,g)\mid Q_0$, use Corollary 4 to obtain a first-side assignment in $[0,A]$ with $P\equiv Q_0\pmod A$. There are $A$ positive first-side weights, each at least $g$, hence

$$\min(P,AB-P)\ge g\tau(A)\ge\max(Q_0,Q_0^*).$$

Consequently $Q_0\le P$ and $P+tgA\le Q_0+BA$. Lemma 6 translates the second-side positions to attain $P$; the shift is nonnegative and the positions remain positive. This completes the induction. $\square$

Filling the empty positions with leaves and applying (1) proves Theorem 1 in Case I.

*Lean correspondence:* Xu.drop_zero, Xu.join_blocks, Xu.select_block, Xu.balance_two, Xu.one_second, Xu.tight_bound, Xu.tight_case, Xu.Rows.sparse.

## 6. Case II: a leafless color class of degree-two vertices

In the remaining cases at least one color class has no leaves; call it $X$, so all $x_i\ge1$. If $A=0$ then all $y_j=0$, and the only first-side position is zero, so $P=Q=0$. Henceforth $A>0$, with $t\le A$ positive second-side weights of total $A$.

First suppose every $x_i=1$. Then $B=A+1$ and $P=\tau(A+1)$ is independent of the first-side order. Assign the positive $y$-weights positions $0,\ldots,t-1$ arbitrarily, yielding $Q_0$. Lemma 5 gives

$$\max(Q_0,(t-1)A-Q_0)\le(t-1)A-\tau(t)
=\tau(A)-\tau(A-t+1).$$

Thus $Q_0<P$ and $Q_0+(A+1-t)A\ge P$. Let $r$ be the least integer with $Q_0+rA\ge P$; then $1\le r\le A+1-t$. Translating by $r$ produces surplus $g=Q-P$ with $0\le g<A$, leaving zero and the final second-side position empty.

If $g\equiv2\pmod3$, not every positive $y$-weight is divisible by three: otherwise $A$, $P=\tau(A+1)$, and $Q$ would all be divisible by three. Starting at the last weight not divisible by three, move that weight and all subsequent positive weights one position right. The increase of the weighted sum is not divisible by three and is at most $A$. Thus the new surplus satisfies

$$0\le g<2A,\qquad g\bmod3\in\{0,1\},$$

and position zero is still available.

Place a leaf $w\in Y$ in position zero, with unique neighbor $i\in X$. Let $k=\lceil g/3\rceil\le A$, and move $w$ left past the final $k$ first-side vertices. Formula (2), with $\ell=1,D_U=2k,D_W=1$, gives a decrease $3k-2J$.

- If $g=3k$, assign $p_i=0$. The neighbor is not crossed, hence $J=0$, including $k=0$.
- If $g=3k-2$, then $k>0$. Assign $p_i=A+1-k$, the leftmost position of the crossed block. After the exchange, the leaf and its neighbor are adjacent, so $J=1$.

Reordering $X$ does not affect $P$. In either case the exchange removes exactly the surplus $g$, proving Theorem 1 in Case II.

*Lean correspondence:* Xu.shift_to_small_surplus, Xu.shift_suffix, Xu.uniform_positions, Xu.Rows.exchange_one.

## 7. Case III: compatible congruences

Continue to assume $X$ leafless, $A>0$, but now some $x_i>1$. Set

$$a=\min_i x_i,\quad
D=\gcd(A,x_1-a,\ldots,x_{A+1}-a),\quad
H=\gcd(D,y_1,\ldots,y_t),$$

using only positive $y$-weights in the last gcd. Suppose $H\mid\tau(A+1)a$.

Put $M=\max(t,D)$. Use Corollary 4 to assign the second-side positive weights positions in $[0,M]$ with moment $Q_0$ satisfying

$$Q_0\equiv\tau(A+1)a\pmod D. \tag{6}$$

We seek a first-side arrangement satisfying

$$P\equiv Q_0\pmod A,\qquad P\ge Q_0,\qquad P^*=AB-P\ge Q_0^*=MA-Q_0. \tag{7}$$

If $D<A$, use Corollary 3, since $A+1>A/D$, to obtain the congruence. Lemma 5 gives $\min(P,P^*)\ge\tau(A+1)$. The second-side upper bound is $MA-\tau(t)$. If $M=t$, this is $\tau(A+1)-\tau(A-t+1)\le\tau(A+1)$; if $M=D$, then $2D\le A$, so the bound is likewise at most $\tau(A+1)$. This yields (7).

If $D=A$, then $M=A$ and the congruence holds for every first-side order. Both second-side moments are at most $A^2$. If $a\ge2$, both first-side moments are at least $2\tau(A+1)\ge A^2$. Otherwise $a=1$, and some $x_i>1$ with $x_i\equiv1\pmod A$, hence some $x_i\ge A+1$. Position this weight at $\lfloor A/2\rfloor$ and place the remaining weights arbitrarily. Both directions have moment at least

$$\tau(A+1)+A\lfloor A/2\rfloor\ge A^2.$$

Thus (7) holds. Use Lemma 6 with $L=0,N=P$; insert the zero weights and apply (1). This proves Theorem 1 in Case III.

*Lean correspondence:* Xu.room_middle, Xu.room_max_spacing, Xu.congruent_case, Xu.Rows.by_equal.

## 8. Case IV: correction of an incompatible congruence

Retain the hypotheses and notation of Case III, but suppose $H\nmid\tau(A+1)a$. Because $H\mid A$,

$$\tau(A+1)a=H\frac{(A/H)(A+1)a}{2}.$$

Nondivisibility implies that $A/H,A+1,a$ are all odd, so $A,H$ are even. Since $H\mid D$, all $x_i$ are odd and all $y_j$ are even. In particular $A\ge2$, $2t\le A$. Direct balancing in a bipartite arrangement is impossible: $H\mid Q$ but $P\equiv\tau(A+1)a\not\equiv0\pmod H$.

### 8.1. Boundary exchange and compensated congruence

Choose a vertex $i\in X$ with minimum weight $u=x_i=a$ and fix $p_i=A$. Let $b$ be the minimum weight among the remaining $A$ vertices. Define

$$D'=\gcd(A,(x_j-b)_{j\ne i})=2L,\qquad A=2Lr.$$

The remaining weight differences are divisible by $H$, so $H\mid D'$. Thus $L$ is a positive integer and $r=A/D'$ divides the odd number $A/H$, making $r$ odd.

There are $B+1-t$ second-side leaves. At most $u+1$ of these are adjacent to $i$; at least

$$B-t-u\ge Au-t\ge A/2\ge L$$

are not. Here we used $B\ge(A+1)u,\ u\ge1,\ t\le A/2,\ 2L\le A$. Choose $L$ such nonadjacent leaves. Plan to place these at the very beginning of the second-side block, and then exchange them with $i$. Formula (2), with $k=1,\ell=L,J=0,D_U=u+1,D_W=L$, gives a decrease of $C=L(u+2)$. Thus we require

$$ Q=P+C,\qquad q_j\ge L\quad(y_j>0). \tag{8}$$

Let $M=\max(t,L)$. Use Corollary 4 with weights $y_j/2$ and modulus $L$ to obtain distinct positions in $[0,M]$ with moment zero modulo $L$. Restore the original weights, giving $Q_0\equiv0\pmod{2L}$. On the first side,

$$C+\tau(A)b=L\bigl(u+2+r(A-1)b\bigr)\equiv0\pmod{2L},$$

because $u,b,r,A-1$ are odd. The fixed position contributes $Au$, vanishing modulo $A$. The remaining $A$ weights are assigned positions $0,\ldots,A-1$, with $A>A/(2L)$. By Corollary 3 we may arrange $P+C\equiv Q_0\pmod A$. If $2L=A$, this congruence holds for every order of the remaining first-side weights, allowing us freely to choose their order in the following bounds.

### 8.2. Translation margins

Set $R=AB-P,\ Q_0^*=MA-Q_0$. To apply Lemma 6 with $N=P+C$ and lower bound $L$, it suffices that

$$Q_0\le P+C-LA,\qquad Q_0^*\le R-C. \tag{9}$$

Always $\min(P,R)\ge u\tau(A+1)$.

First suppose $2L<A$. Since $r=A/(2L)$ is odd, $r\ge3$, so $6L\le A$. The positive $y$-weights are at least two, hence

$$\max(Q_0,Q_0^*)\le MA-t(t-1)\le\frac{A^2+2A}{4}.$$

For $M=L$, this follows from $LA\le A^2/6$. For $M=t$, write $A=2t+z$ with $z\ge0$; the difference between the proposed bound and $tA-t(t-1)$ is $z(z+2)/4\ge0$. The first-side margins satisfy

$$
\begin{aligned}
 P+C-LA&\ge A(A+1)/2-A^2/6\ge(A^2+2A)/4,\\
 R-C&\ge uA(A+1)/2-A(u+2)/6\\
 &=uA^2/2+(u-1)A/3\ge A^2/2\ge(A^2+2A)/4.
\end{aligned}
$$

Thus (9) holds.

Now suppose $2L=A$. Then $M=A/2$, and both second-side moments are at most $A^2/2$. For (9) it suffices to arrange

$$P\ge A^2,\qquad 2R\ge A^2+A(u+2). \tag{10}$$

If $u\ge2$, use $uA(A+1)/2$ as a lower bound in both directions; the second comparison reduces to $(u-1)A\ge2$.

If $u=1$ and every remaining weight is at least three, the fixed vertex of weight one occupies position $A$, giving $P\ge3\tau(A+1)-2A,\ R\ge3\tau(A+1)$. Therefore $P-A^2\ge A(A-1)/2$ and $2R-A^2-3A\ge2A^2$.

Finally suppose $u=1$ and another remaining weight is $1$. In the nonuniform case some remaining weight is greater than $1$. The remaining weights are congruent modulo $A=D'$, so this larger weight is at least $A+1$. Put it at the distinct position $A/2$. Both moments are then at least $\tau(A+1)+A^2/2$. Since $A\ge2$, both inequalities of (10) follow.

All margins are established. Translate the second-side positive weights by $(P+C-Q_0)/A$, using Lemma 6 to obtain (8). Place the chosen nonadjacent leaves at positions $0,\ldots,L-1$, fill unused positions with remaining zero weights, and perform the specified exchange. Formula (2) gives $S'=\tau(n)+C-C=\tau(n)$. This exhausts all cases, completing the proof of Theorem 1. $\square$

*Lean correspondence:* Xu.obstruction, Xu.even_block, Xu.compensate, Xu.offset_order, Xu.small_margins, Xu.large_margins, Xu.offset_case, Xu.Rows.exchange_many.

## 9. Examples and the significance of the boundary position

For the seven-vertex tree obtained by subdividing each edge of the three-leaf star once, the two color-class weight vectors are $(1,1,1)$ and $(2,0,0,0)$. In a bipartite arrangement $P=3$ and $Q$ is even, so no such arrangement attains $21$. A boundary exchange gives a labeling with center $6$ and branches $(6,4,3),(6,1,5),(6,2,7)$. The sum is $(2+1)+(5+4)+(4+5)=21$. The edge lengths $4,5$ repeat: the theorem is not a graceful-labeling assertion.

For a thirteen-vertex example with first-side weights six ones and second-side positive weights $3,2$ and five leaves, we have $A=5,P=15$. The procedure of Section 6 gives $Q_0=2$, then $Q=17$ after translating three positions, and $Q=19$ after shifting the weight $2$ one more position from $4$ to $5$. The surplus $4$ requires the first leaf to cross two vertices. Placing its neighbor at the leftmost crossed position yields $J=1$, correcting $82$ to $78=\binom{13}{2}$. Placing the neighbor at the rightmost crossed position instead yields $J=2$ and the incorrect value $80$. Thus the precise boundary position matters.

For a nine-vertex example with $x=(3,1,1)$ and a unique positive second-side weight $2$, the parameters are $A=2,H=2,L=1$. First-side positions $(1,0,2)$ and second-side positive-weight position $4$ give $P=5,Q=8$. A nonadjacent leaf exchanged with the final first-side vertex corrects $39$ to $36=\binom92$. Full edge lists and labelings are in the examples/ directory.

## 10. Formal statement, checks, and reproducibility

The formal theorem Xu.sum_existence in formal/Xu.lean quantifies over finite types $\mathcal V$ and simple graphs $G$ with hypothesis G.IsTree. Set.BijOn expresses bijectivity onto the closed natural-number interval $[1,|\mathcal V|]$; G.edgeFinset counts unordered edges once, and Nat.dist computes absolute difference. The separate formulation Literal.question in formal/Literal.lean has a type using no project-defined notions. It expresses exactly

$$
\exists\,\sigma:\mathcal V\simeq\{j\in\mathbb N:1\le j\le|\mathcal V|\},\qquad
\sum_{\{u,v\}\in E(G)}|(\sigma(u):\mathbb Z)-(\sigma(v):\mathbb Z)|
=|\mathcal V|(|\mathcal V|-1)/2 .
$$

This is a second formulation of the same result, not a second independent proof. Xu.tri_twice and Xu.tri_eq check the triangular-number quotient.

The original recorded verification used Lean 4.28.0 and Mathlib v4.28.0. Axiom inspection covered 157 explicitly named declarations across 16 proof files; the two final theorems depend on exactly propext, Classical.choice and Quot.sound. The source audit found no sorry, admit, native_decide, or Lean.trustCompiler. Both the module replay and leanchecker --fresh -v Literal succeeded. Replay covers safe, fully defined declarations; the project proof does not depend on unsafe or partial declarations.

The original export of both targets and their transitive dependencies is preserved as proof/trees.ndjson.gz. The independently implemented Rust checker Nanoda checked 10,055 declarations with zero errors under the three-axiom whitelist; negative controls rejected a proof replaced by its proposition and a check removing the choice axiom. These checks support the formal result subject to the specification, exporter, checker and toolchain trust boundaries. They do not constitute peer review or a determination of priority. See logs/lean.log, logs/external.log and proof/NOTICE.md for precise records and source licenses.

From the project root, in a Bash environment with Python 3.9 or newer, run:

    sha256sum -c SHA256SUMS
    bash checks/smoke.sh

The smoke test is not a kernel proof check. For Lean compilation/replay and external checking, follow the exact dependency instructions in README.md, using checks/lean.sh, checks/export.sh, and checks/external.sh.

To reproduce the thirteen-vertex example:

    python3 experiments/construct.py < examples/thirteen.json > demo.json
    python3 experiments/verify.py < demo.json
    python3 checks/illustrations.py

The second command was recorded as PASS n=13 edges=12 S_direct=S_cuts=78. The independent verifier checks tree structure using union-find, bijectivity, direct edge sums, and a second calculation using endpoint prefix sums: an edge of length $d$ crosses exactly $d$ successive cuts. Original computational tests also covered 1,346,024 unlabeled trees of orders at most 20, 835,242 bipartite weight-vector cases, 2,174,501 modular permutation cases, 5,000 randomized modular cases, 10,000 random trees, three 10,000-vertex trees and 11 intentionally invalid certificates. These are overlapping classes of tests; the general existence theorem comes from Sections 2–8 and the formal proof, not finite experimentation. Exact counts are in logs/tests-full.log and the accompanying Chinese report. This English presentation does not claim a new run of Lean or Nanoda.

## 11. References

[1] M. Xu, *Bounds for Maximum Edge-Sums of Trees Under Vertex Labelings and Graceful Labelings*, Mathematics **14**(23) (2026), 4367, Section 7, p. 14. [DOI](https://doi.org/10.3390/math14234367).

[2] R. Ferrer-i-Cancho, C. Gómez-Rodríguez and J. L. Esteban, *The variation of the sum of edge lengths in linear arrangements of trees*, [arXiv:2006.14069v2](https://arxiv.org/abs/2006.14069v2), Appendix C, Theorem 6. Journal version: *Bounds of the sum of edge lengths in linear arrangements of trees*, [DOI](https://doi.org/10.1088/1742-5468/abd4d7).

[3] D. J. Grynkiewicz, F. Philipp and V. Ponomarenko, *Arithmetic-progression-weighted subsequence sums*, [arXiv:1102.5351v2](https://arxiv.org/abs/1102.5351v2), Theorem 1.1. [DOI](https://doi.org/10.1007/s11856-012-0119-8).

[4] [OEIS A000055](https://oeis.org/A000055) (unlabeled trees); [Lean 4.28.0](https://github.com/leanprover/lean4/tree/v4.28.0); [Mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/v4.28.0); [lean4export](https://github.com/leanprover/lean4export); [Nanoda](https://github.com/ammkrn/nanoda_lib).

The original search, current to 27 December 2026, found no published full solution to the specific open problem. Search may omit inaccessible work or results under different terminology; this manuscript does not establish novelty or priority. See notes/literature.md for the search methodology, exclusions and source details.
