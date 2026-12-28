# Unbounded excess valuations in a central binomial gcd

Research draft, 28 December 2026. The target is the final question of [Chan-Liang Chung, arXiv:2612.11603v1, §5, p. 11](https://arxiv.org/pdf/2612.11603v1#page=11). The answer to the proposed bound of two is negative.

For every prime q, integer T ≥ 1 and integer B ≥ 0, there is an even n > max(B,q) with q ∥ n, neither a prime power nor of the form 2^r+2, such that the central coprime index set is nonempty and

    0 < G(n),    n p(n) | G(n),    G(n) ≠ n p(n),
    ν_q(G(n)) − ν_q(n p(n)) ≥ T.

Here P = p(n)^e is the largest prime power at most n. The integer G(n) is the gcd of the binomial coefficients at indices n−P < k < P coprime to n. In fact ν_q(C(n,k)) ≥ T+2 for *every* coprime index 1 < k < n−1. The choice of n may depend on q, T and B. Taking T = 3 refutes the proposed bound. The proof does not classify all exceptional even rows.

## Start here

- [English paper](report/Unbounded.pdf) and [LaTeX source](report/Unbounded.tex). Section 6 proves the least-cutoff definition directly on the constructed rows.
- [Lean source](Growth.lean). Start with `Growth.original` for the expanded statement using the original minimum, or `Growth.unbounded_excess` for the shorter version with b = n−P.
- [Reproduction guide](REPRODUCE.md), [full run](logs/growth-clean.log), [statement audit](logs/match.log), [kernel replay](logs/growth-replay.log), [Nanoda](logs/growth-nanoda.log) and [export inventory](logs/growth-export.log).
- [Chinese proof](report/Unbounded.md), [verification report](STATUS.md) and [source screening](report/Screening.md).
- The earlier [explicit binary family](report/Binary.md) has its own five Lean roots in [Chung.lean](Chung.lean), [finite certificate](certificate/cover.json) and separate logs. The new proof does not import that certificate.

| Scope | Lean roots | Project declarations replayed | Nanoda declarations including dependencies |
| --- | ---: | ---: | ---: |
| Arbitrary prescribed prime and target | 4 | 382 | 11,572 |
| Earlier explicit binary family | 5 | 170 | 7,407 |

The two dependency sets overlap. The three axioms reported for every root are `propext`, `Classical.choice` and `Quot.sound`. The full trust boundary and the compiler-generated helpers excluded from project replay are described in the reproduction guide. This AI-assisted draft has not been peer-reviewed and makes no claim of priority.

## 中文导读

先指定任意一个素数 q、正整数 T 和下界 B，再选取 n>B。完整原始定义见 `Growth.original`，数学证明见 [中文稿](report/Unbounded.md)。两个版本的核验计数分别记录，不应相加。独立检查针对所导出的形式命题，不能替代题意核对与同行评审。
