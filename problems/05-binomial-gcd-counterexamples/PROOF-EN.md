# An infinite family of counterexamples to Chung's proposed bound for the excess valuation of a binomial gcd

**Research manuscript, 28 December 2026.** AI-assisted mathematical research. The finite certificate and the main theorem have been formally verified in Lean 4.24.0; an independent kernel check and a standalone Python verification of the certificate were also performed. This manuscript has not undergone peer review, and no claim of priority is made. The later [English paper](report/Unbounded.pdf) proves a stronger theorem for every prescribed prime, with unbounded excess valuation. That proof has separately passed formal verification; none of its claims is needed for the present explicit binary theorem.

## Abstract

Chung asked whether the excess prime-adic valuation of the greatest common divisor of central binomial coefficients with coprime indices is bounded above by two for even integers that are not prime powers. We give an explicit, infinite family for which the excess valuation at the prime two is at least three. The construction combines Kummer's theorem with a finite congruence certificate: six well-separated powers of two reduce all potentially low-valuation interior indices to 2,766 nontrivial coefficient patterns, each excluded by at least one of 69 moduli. The argument proves divisibility by 32 for every coprime, nonendpoint interior index, not merely those in the central band.

## 1. Formulation and main result

Let $n\ge2$ be an integer. Following Chung [1, pp. 2–3, 8], let $P=p^e$ be the largest prime power not exceeding $n$, where $p$ is prime and $e\ge1$, and put $b=n-P$. Write

$$
B(n)=\{k\in\mathbb Z:b<k<P,\ \gcd(n,k)=1\},\qquad
G(n)=\gcd\left\{\binom nk:k\in B(n)\right\}.
$$

For a prime divisor $q$ of $n$, define

$$\delta_q(n)=v_q(G(n))-v_q(np),$$

whenever the gcd is positive. Here $v_q$ is the ordinary normalized $q$-adic valuation, so $v_q(q)=1$. The question at the end of [1, p. 11] asks whether $\delta_q(n)\le2$ always holds for even $n$ that are not prime powers and satisfy $G(n)\ne np$. The strict inequalities in the central band are essential to the formulation.

**Theorem 1.** There exist infinitely many even integers $n>2$, not prime powers and not of the form $2^r+2$ for any nonnegative integer $r$, with the following properties:

1. $v_2(n)=1$, and the family is unbounded.
2. For every $k$ with $1<k<n-1$ and $gcd(n,k)=1$, one has
   $$32\mid\binom nk.$$
3. For every representation $P=p^e$ of the largest prime power not exceeding $n$, the central band contains $k_0=n/2-2$, and $G(n)>0$.
4. $32\mid G(n)$, $G(n)\ne np$, and
   $$v_2(G(n))\ge v_2(np)+3.$$

Consequently $\delta_2(n)\ge3$, giving a negative answer to Chung's final question, even under any prescribed lower bound on $n$. Although the decomposition stated in [1, Theorem 4.3, p. 8] additionally requires a sufficiently large parameter, our proof is independent of that decomposition. The constructed integers can be arbitrarily large.

## 2. Construction of the family

The full integers $M,E_1,\ldots,E_6$ and the 69 moduli used below are specified explicitly in the accompanying file [certificate/cover.json](certificate/cover.json). For each $t\in\mathbb Z_{\ge0}$, define

$$
y_i=2^{E_i+tM},\qquad X_i=8y_i,\qquad n_t=2+\sum_{i=1}^{6}X_i.
\tag{1}
$$

The exponents $E_i$ are pairwise distinct, any two differ by at least five, each is at least four, and $M>0$. These conditions are checked by the certificate verifier.

It follows immediately that the sequence $n_t$ is strictly increasing. Each $n_t$ has exactly seven nonzero binary digits and is congruent to two modulo four. As $n_t>2$, it has an odd prime divisor in addition to its factor two and is therefore not a prime power. Its number of nonzero binary digits also excludes the form $2^r+2$.

**Lemma 2 (nonempty central band).** For any $n=n_t$ from (1), and any largest prime power $P=p^e\le n$, the integer $k_0=n/2-2$ belongs to $B(n)$.

**Proof.** Let $X=\max_i X_i$ and $R=n-X$. The other five summands are each at most $X/32$, and $X\ge128$. Hence
$$R+4\le 6+5X/32<X.$$
Since $X$ is itself a prime power and $n$ is not a prime power, $X\le P<n$. Thus $1\le b\le R$.

The inequality $R+4<X$ implies
$$R<n/2-2<X.$$
Moreover, $n\equiv2\pmod4$, so $k_0$ is odd. Any common divisor of $n$ and $k_0$ divides $n-2k_0=4$; since $k_0$ is odd, their greatest common divisor is one. We have proved $b<k_0<P$. In particular, the defining family for $G(n)$ is nonempty and consists of positive integers, whence $G(n)>0$. □

## 3. Reduction to finitely many low-carry patterns

Let $s_2(u)$ denote the sum of the binary digits of a nonnegative integer $u$.

**Lemma 3 (low-valuation patterns).** Suppose that $n=n_t$, that $1<k<n-1$, that $gcd(n,k)=1$, and that $v_2\binom nk\le4$. Then there exist integers $c_1,\ldots,c_6\in\{0,1,\ldots,8\}$ such that

$$
k=1+\sum_{i=1}^6c_i y_i,\qquad
\sum_{i=1}^6w(c_i)\le3,
\tag{2}
$$

where
$$w(c)=s_2(c)+s_2(8-c)-1.$$
In addition, the vector $(c_1,\ldots,c_6)$ is neither $(0,\ldots,0)$ nor $(8,\ldots,8)$.

**Proof.** Since $n$ is even and $k$ is coprime to $n$, both $k$ and $n-k$ are odd. By Kummer's theorem [2], equivalently its binary digit-sum formulation,
$$
s_2(k)+s_2(n-k)=s_2(n)+v_2\binom nk\le7+4=11.
$$
Write each of $k$ and $n-k$ as a sum of distinct powers of two, coloring the two collections differently. Remove their respective unit summands. The remaining multiset contains at most nine terms and has sum $\sum_{i=1}^6 X_i$.

Repeatedly merge any two equal powers of two into their double. Each merge decreases the number of terms by one, and the process terminates with distinct powers of two. The uniqueness of the binary expansion implies that the terminal collection consists precisely of $X_1,\ldots,X_6$. Thus at most three merges occurred.

Record the process as a forest of binary trees, in which the six terminal terms are the roots and the original colored terms are the leaves. Reversing the merges amounts to splitting a power of two into two halves. No root-to-leaf path has more than three splitting steps, since there were at most three merges in all. Therefore each leaf in the tree with root $X_i=8y_i$ is one of $X_i,X_i/2,X_i/4,X_i/8$, and in particular is an integral power of two times $y_i$.

Let the sum of the leaves of the first color in the $i$-th tree be $c_i y_i$. The sum of the leaves of the other color is then $(8-c_i)y_i$, where $0\le c_i\le8$. Dividing these two collections by $y_i$ gives representations of $c_i$ and $8-c_i$ as sums of powers of two, with repetitions allowed. Any such representation of $z$ uses at least $s_2(z)$ terms: merging equal powers of two cannot increase the number of terms. Thus the number of leaves in that tree is at least $s_2(c_i)+s_2(8-c_i)$. A binary splitting tree with $a$ leaves has $a-1$ splitting nodes, so the number of splits in the $i$-th tree is at least $w(c_i)$. Summing over the six trees yields (2).

The all-zero vector gives $k=1$. The all-eight vector gives $k=1+\sum_i X_i=n-1$. Both are excluded by hypothesis. □

The weights are explicitly
$$\bigl(w(0),\ldots,w(8)\bigr)=(0,3,2,3,1,3,2,3,0).$$
There are $64,192,624,1888$ vectors of total weight exactly $0,1,2,3$, respectively. Equivalently these are the coefficients of $z^0,z^1,z^2,z^3$ in $(2+z+2z^2+4z^3)^6$. Removing the two endpoint vectors leaves exactly 2,766 candidate patterns.

## 4. Congruence certificate and proof of Theorem 1

For each modulus $d$ listed in [certificate/cover.json](certificate/cover.json), the finite certificate verifies
$$
d>1,\qquad 2^M\equiv1\pmod d,\qquad
u_i:=2^{E_i}\bmod d,\qquad
2+8\sum_{i=1}^6 u_i\equiv0\pmod d.
\tag{3}
$$

It additionally verifies the following finite covering assertion: for every nonendpoint vector $\mathbf c\in\{0,\ldots,8\}^6$ satisfying $\sum_i w(c_i)\le3$, at least one of the 69 moduli $d$ satisfies
$$1+\sum_{i=1}^6c_i u_i\equiv0\pmod d.\tag{4}$$

These identities can be checked directly by exact integer arithmetic. They hold independently of the algorithm that found them, and primality of the moduli is unnecessary for the argument.

**Proof of Theorem 1.** Suppose, for contradiction, that $n=n_t$ and that an interior coprime index $k$ has $v_2\binom nk\le4$. Lemma 3 supplies a nonendpoint vector satisfying (2). Select a modulus satisfying (4). By (3),
$$y_i=2^{E_i+tM}\equiv u_i\pmod d.$$
Equations (1) and (3) imply $d\mid n$, while equations (2) and (4) imply $d\mid k$. This contradicts $gcd(n,k)=1$, since $d>1$.

Every coprime index with $1<k<n-1$ thus satisfies $v_2\binom nk\ge5$, i.e. $32\mid\binom nk$. Since $P<n$ and $b\ge1$, all central-band indices are interior indices. Lemma 2 ensures that the band is nonempty. Consequently $32\mid G(n)$, and $v_2(G(n))\ge5$. On the other hand, $v_2(n)=1$ and $p$ is prime, so $v_2(np)\le2$. Hence
$$v_2(G(n))\ge v_2(np)+3,$$
which establishes both $G(n)\ne np$ and $\delta_2(n)\ge3$. The strict monotonicity and exclusion of the two special forms were proved in Section 2. □

## 5. Verification and reproducibility

The finite certificate is reproduced by running, from the project root, with Python 3.10 or later,

```sh
python3 tools/verify.py
```

This program enumerates all $9^6=531441$ candidate vectors, checks the stated weight counts, discards the two endpoint vectors, and independently computes the modular powers directly from the full exponents. It does not rely on the searcher's coverage assertions. The program uses only the Python standard library, and the recorded results are in [logs/verify.log](logs/verify.log).

The optional generator `tools/search.py`, which uses NumPy and SymPy and should be run in an empty directory, recreates the certificate search and writes `test.json`. At each new modulus, the search partitions the six coordinates into groups with two possible residue values in order to maximize the number of uncovered vectors hit. It combines compatible exponent congruences by the generalized Chinese remainder theorem. This is a discovery method, not a trusted component of the proof.

### Formal verification

The formal implementation uses Lean 4.24.0 and Mathlib v4.24.0. The definitions in [Chung/Band.lean](Chung/Band.lean) use the actual standard `Nat.choose`, prime factorization, a maximum over prime powers, the strict central band, and the finite-set gcd. The Lean proof uses a layer-by-layer binary residue decomposition as an alternative realization of the mathematical low-carry argument above. The exported results in [Chung.lean](Chung.lean) are:

- `Chung.interior`: every interior coprime index gives a binomial coefficient divisible by 32;
- `Chung.family_counterexample`: the exact counterexample property of every member of the infinite family, including existence of a maximum and validity for every representation of that maximum;
- `Chung.family_not_special`: no member has the form $2^r+2$;
- `Chung.infinitely_many`: infinitely many distinct counterexamples with the special form excluded;
- `Chung.refute_bound`: the proposed upper bound is false for every lower cutoff on $n$, with the strict central-band nonemptiness and prime-divisor conditions explicitly imposed.

The code computes the coverage using `decide +kernel`, not `native_decide`. The five exported theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The proof contains no `sorry`, user-added axiom, or `Lean.trustCompiler` dependency. The standard implementation of natural-number subtraction in the Lean definition of `δ` is harmless here: the formal result directly establishes the stronger inequality `(G n P).factorization 2 ≥ (n*p).factorization 2 + 3`, making the two interpretations agree on the examples.

Lean's `Environment.replay` rechecked 170 safe project declarations in an environment containing only external imports; five unsafe or partial definitions were excluded by the replay interface. This was not a replay of all of Mathlib. Furthermore, `lean4export` v4.24.0 (commit `f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd`) exported the dependency closure of the five principal results, and Nanoda 0.4.33 (commit `7aa17cf6d5aca6a298db935f5a317076db2d1e25`) independently checked 7,407 declarations under the same three-axiom whitelist with zero errors. Underscores in Nanoda's printed output denote its suppression of proof terms, not incomplete proof placeholders. These operations remain subject to the ordinary implementation-level trust boundary of the checkers, exporter, compiler and hardware; formal statement matching and scholarly novelty are distinct from kernel acceptance.

With elan installed and access to the dependencies, the complete formal project can be rebuilt by

```sh
lake update
USE_FRO_CACHE=1 lake exe cache get Mathlib.Data.Nat.Choose.Factorization Mathlib.Algebra.GCDMonoid.Finset Mathlib.Algebra.GCDMonoid.Nat Mathlib.Data.Nat.ModEq Mathlib.Data.Nat.Prime.Pow Mathlib.Data.Nat.PrimeFin Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.IntervalCases Mathlib.Tactic.LinearCombination Mathlib.Algebra.IsPrimePow
lake env bash tools/check.sh
```

The `USE_FRO_CACHE=1` option selects an alternate public Mathlib cache; it may be omitted when the default service is available. To run the independent verification, first build the cited versions of `leanprover/lean4export` (with `lake build`) and `ammkrn/nanoda_lib` (with `cargo build --release --locked`). Place the binaries on `PATH` or set `LEAN4EXPORT` and `NANODA` to their absolute paths, then run

```sh
lake env bash tools/check-nanoda.sh
```

The script `tools/generate_lean.py` constructs `Chung/Data.lean` from the JSON file's six base exponents, common increment and modulus-period pairs. Lean computes the candidate list and modular powers itself and checks the covering assertion directly, without requiring trust in the generator. The original Chinese audit, more detailed commands and saved verification records are in [STATUS.md](STATUS.md) and `logs/`. The package's original file integrity can be checked with `sha256sum -c SHA256SUMS`.

## 6. Relationship to prior work and scope

At the time of the original search (28 December 2026), the public discussion [3] documented computations through $2\times10^6$ and $10^8$ on 10 and 23 December, respectively. Ouazani's Zenodo record [4] and its DataCite abstract likewise reported the absence of counterexamples in finite tested ranges. Such observations are finite computations rather than proofs of the proposed bound.

Public solutions were already reported for the odd case of Chung's Conjecture 5.2 [5] and the infinitude of even exceptions [6]. The present work addresses only the final valuation-bound question on p. 11 of [1], and makes no claim to solve the general classification, Conjecture 5.1, or Conjecture 5.3. The initial candidate screening also considered Zelinsky's Conjecture 1 on small components and Pudelko's Conjecture 3 on a prime-power recurrence; the two were excluded from this study after finding previously reported results, namely [7] and [8].

No publicly indexed complete proof or counterexample addressing Chung's final valuation-bound question was located during the original search. Public indexing is incomplete, and this observation is not sufficient to determine priority or independently establish novelty. The manuscript has not been peer-reviewed.

## References

1. C.-L. Chung, *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*, 7 December 2026, [arXiv:2612.11603v1](https://arxiv.org/abs/2612.11603v1); final question on [p. 11](https://arxiv.org/pdf/2612.11603v1#page=11).
2. E. E. Kummer, *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*, J. Reine Angew. Math. 44 (1852), 93–146. Kummer's theorem identifies the exponent of a prime dividing a binomial coefficient with the number of carries when its lower index and complementary index are added in that prime base.
3. The Omega Institute, trureturing, [public discussion #42912](https://github.com/the-omega-institute/trureturing/issues/42912).
4. C. Ouazani, [Zenodo record, DOI: 10.5281/zenodo.25564636](https://doi.org/10.5281/zenodo.25564636).
5. trureturing, [Chung's central binomial gcd Conjecture 5.2](https://www.trureturing.org/research/chung-2026-central-binomial-gcd-conjecture-5-2/).
6. trureturing, [Infinitely many even exceptions to Chung's central binomial gcd](https://www.trureturing.org/research/chung-2026-central-binomial-gcd-even-infinitude/).
7. Mathfell, [Zelinsky, primitive nondeficient numbers with at most eight prime factors](https://mathfell.com/claims/zelinsky-primitive-nondeficient-eight-primes-2026-12-24).
8. The Omega Institute, trureturing, [public discussion #44155](https://github.com/the-omega-institute/trureturing/issues/44155).
