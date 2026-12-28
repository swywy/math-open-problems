# 查重记录与边界

这里只记录第五题选题时查过的三份原始文献。其他候选没有列作本项目结果。检索记录截至 2026-12-28 UTC，公开索引、讨论串与预印本可能继续更新。

## 所选问题

Chan-Liang Chung，[arXiv:2612.11603v1](https://arxiv.org/abs/2612.11603v1)，2026-12-07。第 2 页给出最小宽度 b(n) 和最大素数幂 P 的关系，第 2 至 3 页引入 B₁(n)，第 8 页定理 4.3 用 ν_q(gcd B₁(n))−ν_q(np) 定义超额。[第 11 页末题](https://arxiv.org/pdf/2612.11603v1#page=11) 先要求分类满足 G(n)≠np 的非素数幂偶数，接着问排除 2^r+2 后是否仍有无穷多个，最后问这些 n 和所有素数 q 的超额是否至多为 2。本项目针对最后一句。所构造的 n 可任意大，q 是 n 的素因子，带内存在互素下标。无需规定未在定理 4.3 中定义的其他指数。

- [公开讨论 #42912](https://github.com/the-omega-institute/trureturing/issues/42912) 包括 AI 辅助的检验。Cheikh Ouazani [12 月 23 日报告](https://github.com/the-omega-institute/trureturing/issues/42912#issuecomment-7993088884) 把范围推进到 10⁸，报告所验非空中心带内无超额大于 2 的偶数例外。这一结论有明确的有限范围。
- [Ouazani 的 Zenodo 记录](https://doi.org/10.5281/zenodo.25564636) 的标题也提到 Chung 的反例。须分辨 [奇数猜想 5.2](https://www.trureturing.org/research/chung-2026-central-binomial-gcd-conjecture-5-2/) 和 [偶数例外的无穷性](https://www.trureturing.org/research/chung-2026-central-binomial-gcd-even-infinitude/)，两者已有公开进展，均不足以推出每个固定素数处的无界性。
- 检索时没有找到解决第 11 页末句的公开证明或反例。不能由此认定首创。此稿不提供全部偶数例外分类，也未处理猜想 5.3 的特殊行。
- 本地核对的 Chung 原文 PDF 的 SHA-256 为 `34d579750b50d5bf5371b4f78692582fecca137a8d5a7956258adc93d65f1eaf`。原文版权由其权利人持有，本包以链接和数学记号标明出处。

## 选题时另两项文献

**Joshua Zelinsky 的小分量猜想。** [JIS 原文猜想 1，第 2 页](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.pdf#page=2)。若 n=∏pᵢ^{aᵢ} 满足 σ(n)≥2n 且所有正真因子 d 都满足 σ(d)<2d，则是否必有某个 i 满足 pᵢ^{aᵢ+1}<2 rad(n)？[公开协作记录](https://mathfell.com/claims/zelinsky-primitive-nondeficient-eight-primes-2026-12-24) 报告了至多八个不同素因子的情形。该范围声明与[另一份证书记录](https://the-omega-institute.github.io/trureturing-mdbook/Library/Certificates/zelinsky2026smallcomponent.html)应分别核对，未对一般猜想作结论。

**Marc T. Pudelko 的周期计数。** [arXiv:2510.24882v5，猜想 3，式 (6)](https://arxiv.org/pdf/2510.24882v5#page=4)。给定素数 p 与正整数 j、m，d=p^j−p^{j−1}，考察特征多项式 Φ_{p^j} 的模 m 递推，对所有长度 d 的初值向量，按最小周期块的循环平移等价计数。令 M(p,r)=(1/r)∑_{u|r}μ(u)p^{r/u}。猜测总数为

    p|m 时，(m^d−∑_{i=0}^{j−1}p^i M(p,p^i))/p^j + ∑_{i=0}^{j−1}M(p,p^i)；
    p∤m 时，(m^d−1)/p^j + 1。

[讨论 #37572](https://github.com/the-omega-institute/trureturing/issues/37572) 与 [#44155](https://github.com/the-omega-institute/trureturing/issues/44155) 已有重合的证明和形式化记录。计数公式和每种候选长度均实际出现是两件事，须考虑退化模数。这一候选在第五题筛选时已排除。
