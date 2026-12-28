# Chung 第 5 节末问的反例族 · 机器核验版

2026-12-28。反例族已通过 Lean 4.24、Lean 内核回放、独立 Nanoda 与 Python 验证。核验范围与复现步骤见同包 STATUS.md。尚未经同行评审，不作首创性声明。

## 1　原题与答案

Chan-Liang Chung，《On the greatest common divisor of central binomial coefficients with coprime lower and upper indices》，[arXiv:2612.11603v1](https://arxiv.org/pdf/2612.11603v1#page=11)，2026-12-07。按第 2 页，令 P=p^e 是不超过 n 的最大素数幂（e≥1），b=n−P。设

    G(n) = gcd { C(n,k) : b < k < P, gcd(n,k)=1 }.
    δ_q(n) = v_q(G(n)) − v_q(n p)  (q 为 n 的素因子).

第 11 页最后一问是，对于非素数幂、G(n)≠np 的偶整数 n，是否对所有素数 q 都有 δ_q(n)≤2？我们在 q=2 给出否定答案。中心带严格不含两端，下文还显式证明带内有可用下标。第 8 页定理 4.3 的分解陈述另有一个充分大条件，本文的 n 可以任意大，不使用该分解。

## 2　可复核的无限族

完整整数 M、E₁,…,E₆ 及 69 个模数请见同包 certificate/cover.json。对任意非负整数 t，取

    y_i = 2^(E_i + t M),   X_i = 8 y_i,
    n = 2 + X₁ + ⋯ + X₆.

指数互异、两两相差至少 5，min E_i ≥ 4 且 M>0。于是 n 严格递增，有七个非零二进制位且 n≡2 (mod 4)。因此 n 有奇素因子，又为偶数，非素数幂，亦非 2^r+2。设 X 是最大的 X_i，R=n−X。因其余五项每项至多 X/32 且 X≥128，有 R+4<X。由 X≤P<n，得 1≤b≤R。令 k₀=n/2−2，则 R<k₀<X，且 k₀ 是奇数，任何 k₀ 与 n 的公因数均整除 n−2k₀=4，故两者互素。中心带确实非空，G(n)>0。

## 3　进位约束压缩为 2766 个情形

记 s(u) 是 u 的二进制数位和。对于带内互素的 k，有 k 与 n−k 均为奇数。若 v₂(C(n,k))≤4，Kummer 定理给出

    s(k)+s(n−k) = s(n)+v₂(C(n,k)) ≤ 7+4=11.

把 k、n−k 各自写成互异的 2 幂之和，给两组幂加上不同颜色。去掉各自的 1 之后，剩下至多 9 项，和恰为 Σ X_i。不断将相同的两幂合并为其两倍，最终按二进制唯一性恰剩六个 X_i。因此至多合并三次。保留合并树，从这六个根逆向分裂还原各个叶子，每棵树中的叶子都是对应根 X_i 的 1、1/2、1/4 或 1/8 倍。

设第 i 棵树中属于 k 的叶子之和是 c_i y_i，其中 c_i∈{0,…,8}。属于 n−k 的叶子和便是 (8−c_i)y_i。分别除以 y_i 后，每片叶子仍是 2 的幂。表示整数 z 至少需要 s(z) 个 2 的幂，故第 i 棵树的分裂次数至少是 w(c_i)=s(c_i)+s(8−c_i)−1。于是

    k = 1 + Σ c_i y_i,   Σ w(c_i) ≤ 3,
    (w(0),…,w(8)) = (0,3,2,3,1,3,2,3,0).

全零和全八分别给 k=1 与 n−1，均在中心带外。其余可能取值数量为 2766。

## 4　有限同余证书

对每个模数 d，验证 d>1，2^M≡1 (mod d)，并令 u_i=2^E_i mod d。核对 2+8Σu_i≡0 (mod d)。再对上面的每个非端点向量验证至少有一个这样的 d 使 1+Σc_i u_i≡0 (mod d)。这些恒等式使 d 同时整除 n 和 k，违反互素性。仅需模数大于一，无须假设是素数。由此所有可用下标均有 v₂(C(n,k))≥5，故 32 整除 G(n)。反之 v₂(np)≤2，因为 v₂(n)=1，p 是素数。这就证明 G(n)≠np 且 δ₂(n)≥3，否定了原问的全称上界。

证明的有限部分可以直接运行 python3 tools/verify.py 复算，无须第三方库。程序枚举全部 9^6 个向量，按权重 0、1、2、3 各有 64、192、624、1888 个，剔除两个端点后全部覆盖。它独立用模幂从完整指数出发，不读取搜索器的覆盖判定。首轮日志在 logs/verify.log。工具 tools/search.py 用 NumPy 和 SymPy 重现搜索，需在空目录运行，输出 test.json。算法在每个新模数下选两种剩余值给六个坐标分组，最大化当前未覆盖向量的命中数，以广义中国剩余定理合并指数同余式。搜索只负责找证书。

## 5　查重边界

- [公开讨论 #42912](https://github.com/the-omega-institute/trureturing/issues/42912) 的 12 月 10 日、23 日记录分别检验到 2×10⁶、10⁸。Cheikh Ouazani 的 [Zenodo 记录](https://doi.org/10.5281/zenodo.25564636) 和 DataCite 摘要也说明有限范围没有反例。我们未把这些计算本身当成证明。
- 同文[奇数猜想 5.2](https://www.trureturing.org/research/chung-2026-central-binomial-gcd-conjecture-5-2/)和[偶数例外无穷性](https://www.trureturing.org/research/chung-2026-central-binomial-gcd-even-infinitude/)已有公开结果，此处只计算第 11 页最后一个指数上界问题，不主张解决一般分类、猜想 5.1 或 5.3。
- 初筛另查了 Zelinsky 的小分量猜想 1 和 Pudelko 的素数幂阶递推猜想 3。前者已有[八个素因子以内的分情形声明](https://mathfell.com/claims/zelinsky-primitive-nondeficient-eight-primes-2026-12-24)，后者有[直接公开证明记录](https://github.com/the-omega-institute/trureturing/issues/44155)，本项目不将其计入。筛选依据另见同包 report/Screening.md。
- 截至本次检索未找到对 Chung 最后一个指数问题的公开证明或反例。公开索引不完全，不能据此确定优先权。
