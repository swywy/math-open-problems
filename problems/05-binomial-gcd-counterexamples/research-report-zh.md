# 第五题 · 每个固定素数的超额指数都无界

2026-12-28。下文回答 Chan-Liang Chung [原文第 5 节最后一问](https://arxiv.org/pdf/2612.11603v1#page=11)。按原文第 2、3、8 页的记号，P=p^e 是不超过 n 的最大素数幂，e≥1。令

    I(n) = {k ∈ ℤ | n−P < k < P, gcd(n,k)=1},
    G(n) = gcd { C(n,k) | k ∈ I(n) },
    δ_q(n) = ν_q(G(n)) − ν_q(n p).

原问是非素数幂且 G(n)≠np 的偶数 n 是否总满足 δ_q(n)≤2。**答案为否。** 下述定理取 T=3 已足够反驳，任意正整数 T 则给出无界性。先指定一个素数 q、目标 T 和下界 B，再选取 n>B，允许 n 依赖这三个参数。没有主张同一个 n 对所有素数同时成立。

加强证明独立于原有 69 模数证书。Lean 的完整原始定义版为 `Growth.original`，另有 `Growth.unbounded`、`Growth.infinitely_many`、`Growth.unbounded_excess`。英文证明见 `report/Unbounded.pdf`。两项结果各自的核验记录见 `STATUS.md`。尚未经同行评审，不作首创性声明。

**定理。** 任给素数 q 及正整数 T，存在任意大的偶数 n，满足 q 恰好一次整除 n，n 不是素数幂，n 不形如 2^r+2，而且对所有 1<k<n−1 且 gcd(n,k)=1 的下标，均有 v_q(C(n,k))≥T+2。其中心带含有互素下标，G(n)>0，np|G(n)，G(n)≠np，且 δ_q(n)≥T。

## 1. 辅助素数

给定整数 g≥2，存在任意大的素数 l 不整除 g，使 h=ord_l(g) 满足 h^15>l^7。取 m=2^b、N=m^15 且 b≥80g。若每个不超过 2N 且不整除 g 的素数的阶都不超过 2m^7，则 C(2N,N) 的每个素因子都整除正整数 U=g∏_{i=1}^{2m^7}(g^i−1)。Kummer 定理给每个指数上界 log₂(2N)=15b+1。所以

    2^N ≤ C(2N,N) ≤ U^(15b+1) ≤ g^((1+4m^14)(15b+1)),

第一步把中央二项系数写成 ∏(1+N/i)，每个因子至少是 2。按 2 为底取对数，右端至多 80gb m^14≤b²m^14<m^15=N，因为 log₂g≤g 且 b≥5 时 b²<2^b，矛盾。所得 l 的阶超过 2m^7，其十五次方大于 (2m^15)^7，且 l 随 b 无界。

## 2. 不同乘法陪集的有界加法覆盖

设 l>2^30 为素数，H≤F_l^× 的阶 h 满足 h^15≥l^7。证明任意 L=2^12=4096 个 H 的非零乘法陪集之和是整个域。允许重复，不要求陪集代表相同。多于 L 项时固定多出的项即可。

设 A、B 是非空子集，大小 a、b。写 E_r=|{(x,y,x',y')∈A×B×A×B:x+ry=x'+ry'}|。则

    |A+rB| E_r ≥ a²b²，  Σ_{r∈F_l} E_r = l ab + a²b(b−1).

前式由柯西不等式，后式按 y=y' 与否计数。因此有 r 使 2|A+rB|≥min(l,ab)。若 BH=B，则对 r∈H 都有 E_r=E_1。各 E_r−a²b²/l 非负，总和≤l ab，故若 abh>l²，就有 E_1<2a²b²/l，进而 |A+B|>l/2。

若 AH=A，a>1，令 D=|3A−3A|，此处 3A 是三个 A 的和集。断言

    2D ≥ min(l,ah).

取 R=(A−A)/(H−H)，只用非零分母。若 R 是全域，选取上一段适于 A,H 的 r=(x−x')/(u−v)，则 (u−v)(A+rH) 包含于 2A−2A，从而得证。若 R 是真子集，取 A 中非零元 z。平移 z 在素域上生成整个加法群，且 R 非空，故存在 r∈R 使 r+z 不在 R。此时 (a₀,h₀)↦a₀+(r+z)h₀ 在 A×H 上单射。乘以 r 的分母 u−v 后，像含于 3A−3A，因为 (u−v)a₀+(x−x')h₀+z(u−v)h₀ 是三个 A 元素之和减去另外三个。这就证明断言。

由 [Plünnecke–Ruzsa 不等式](https://arxiv.org/pdf/1101.3507#page=2)（对基集 B 与加数集 A 应用），D≤(|A+B|/b)^6 b。若 A、B 都是 H 不变的，且 a^30,b^30≥l^j，14≤j≤23，则

    2^30 |A+B|^180 ≥ b^150 min(l^30,a^30 h^30) ≥ l^(6j+7).

由 l>2^30 得 |A+B|^30≥l^(j+1)。从单个陪集的 j=14 开始两两合并 10 轮，保持 H 不变，每个 1024 项块的大小的 30 次方至少为 l^24。两块合并时 (abh)^30≥l^(24+24+14)>l^60，故 2048 项的和集大于半域。两个这样的和集相加得到全域，覆盖引理得证。

## 3. 预先处理单侧稀疏的模板

写 Q=q^T，构造 n=q+Q Σ_{i=1}^s q^{e_i}，e_i 初始相同，后续允许分别加公共步长的非负整数倍。共同的步长只增为原来的倍数，确保先前安排的同余关系一直保留。最终各 e_i 足够大、互异。

模板为

    k=c+Σ d_i q^{e_i},  1≤c<q,  0≤d_i≤Q,

至多 T 个 d_i 严格介于 0 和 Q 之间。置 W=(L+T)Q。取 S 为从 1 至 q+Wq²+7 中所有不被 q 整除的整数之积。每个 c+u q²（1≤c<q，0≤u≤W）都整除 S，且 2、7 各自等于 q 或整除 S。取 D 为 q 模 S 的正周期，并选取任意大的正整数 s 使 q+sQ q²≡0 (mod S)。这是一个线性同余式，因 Q q² 与 S 互素必有解。对所有 e_i≡2 mod D，均有 S | n。于是 n 必为偶数且 7|n，而 2 的幂模 7 仅可能为 1、2、4，故 n≠2^r+2。又 n≡q mod q²。

若模板中 d_i=Q 的项少于 L 个，则 u=Σd_i≤W。有 k≡c+u q² mod S，所以 c+u q² 同时整除 k 和 n。该因子为 1 时必有 c=1、u=0，即 k=1。若 d_i=0 的项少于 L 个，则以 n−k 代 k，参数变成 q−c 和 Q−d_i，同理仅需排除 n−1。

## 4. 逐个处理其余模板

s 已固定，模板有限。若有至少 L 个 0 和 L 个 Q，取当前指数 e_i 和步长 D。对 g=q^D 使用第 1 节，得到足够大素数 l 使 H=⟨q^D⟩ 满足第 2 节。让 e_i 独立增加 D t_i，此时 Q q^{e_i} 可独立取遍各自非零陪集。先固定所有中间系数项。系数为 Q 的一组只影响 k 而不影响 n−k，系数为 0 的一组只影响 n−k 而不影响 k。用第 2 节分别使二者都为 0 mod l。把步长乘以 q 模 l 的一个正周期后固定这个条件，继续处理下一模板。最终从尾项往前逐项把指数拉开足够大的间距，仍可使 n 任意大。模板只依赖 s、q、Q 和 T，没有循环选择。

## 5. 从低赋值到模板

最后从末项往前选定指数时，要求每个 e_i≥2 且其尾部余数满足

    R_i = q + Q Σ_{j>i} q^{e_j},     R_i+4 < q^{e_i}.

固定后面的指数后，前一项总能在指定等差数列中任意增大。按 Kummer 定理，ν_q(C(n,k)) 就是正整数 j 中满足 n mod q^j < k mod q^j 的个数。这也可直接由三个阶乘的素因子指数公式相减得到。若 1<k<n−1、gcd(n,k)=1 且赋值至多 T+1，则 j=1 必被计入，更高处至多还有 T 次。

从最高项开始，写当前一对为 n′=R+Qq^e、k′=u+dq^e，其中 0≤u<q^e、k′≤n′。于是 0≤d≤Q。若 u>R，则 j=e,…,e+T 全部被计入，共 T+1 次，与剩余预算矛盾。因此 u≤R。此时若 0<d<Q，则 R<k′<q^{e+T}，所以 j=e+T 必被计入。新的一对 (R,u) 的全部计数位置都小于 e，并与原来在这些位置的计数一致。故剥去一项时高位预算不会增加，每个严格中间系数至少消耗一次。迭代至 (q,c)，有 1≤c<q，因为 c≤q 且 q 不整除 c。于是得到第 3、4 节已排除的模板，矛盾。

## 6. 回到原题

令 X=Qq^{e₁}。它是素数幂，且 n−X+4<q^{e₁}≤X/2。因为 14|n，n 有至少两种不同素因子，故 X≤P<n 且 n+4<2P。当 n/2 为偶数时取 k₀=n/2−1，为奇数时取 k₀=n/2−2。这个奇数满足 n−P<k₀<P，它与 n 的公因数整除 n−2k₀∈{2,4}，故两者互素。于是 I(n) 非空且 G(n)>0。

又因 P<n，带内每个下标都严格介于 1 和 n−1 之间。故 q^{T+2}|G(n)。另一方面 q∥n 且 p 为素数，所以 ν_q(np)≤2。相减得 δ_q(n)≥T≥1，特别有 G(n)≠np。

## 7. 核对最初的宽度定义和基准因子

原文第 2 页首先把 b(n) 定义为最小的非负整数 b，使 **全部** b<k<n−b 的 C(n,k) 有大于 1 的公因子。这里只在构造出的 n 上证明 b(n)=n−P，不借用一般结论。互素筛选在定义 G(n) 时才出现。

取 b=n−P。对任意 b<k<n−b，k 和 n−k 都小于 P=p^e，两者之和至少是 P。因此在 p 进制第 e 级有进位，p 整除 C(n,k)。

反过来，取 0≤a<n−P。若 a<k<n−a 的全部 C(n,k) 有非平凡公因子，取其一个素因子 r。设 z 为不超过 n 的最大非负整数次 r 幂，容许 z=1，取 j=z⌊P/z⌋。由 z≤P 和 0≤P−j<z≤j 得 j>P/2。第 6 节的分隔条件给出 2(n−P)≤2(n−X)<X≤P。因此

    a < n−P < P/2 < j ≤ P < n−a.

对任一 i≥1，要么 r^i≤z 且 r^i|j，要么 r^i>n。因此任何一级都没有借位，r 不整除 C(n,j)，矛盾。最小性得证。

再令 k 与 n 互素，仍满足 n−P<k<P。由于 n−1≥P，同样的进位说明 p 整除 C(n−1,k−1)。由 k C(n,k)=n C(n−1,k−1)，知 n 整除 C(n,k)。如果 p 不整除 k，直接消去与 np 互素的 k 即得 np 整除 C(n,k)。若 p 整除 k，则 p 不整除 n，合并 p 与 n 的整除性即得同一结论。因此 np|G(n)，超额指数也是正整数 G(n)/(np) 的 q 赋值。证毕。

本节形式证明见 `Growth/Width.lean`。在 `Growth.original` 的陈述中可以直接看到最小宽度、互素筛选、最大公约数及整数赋值之差。

# 第五题 · 完整核验记录

2026-12-28 UTC。两个证明的入口、核验日志和统计分开记录。均未对外发布，未获同行评审，不作优先权声明。

| 结果 | Lean 根定理数 | 内核回放的项目安全声明 | 跳过的编译辅助声明 | Nanoda 检查的含依赖声明 |
| --- | ---: | ---: | ---: | ---: |
| 任意指定素数的超额指数无界，Growth.lean | 4 | 382 | 11 | 11,572 |
| 原来的显式二进制反例族，Chung.lean | 5 | 170 | 5 | 7,407 |

两组有共同依赖，计数不可相加。下文给出加强结论的核验边界与原显式反例的单独证据。

## 任意指定素数的加强定理

- `Growth.original` 在陈述中用基础库语言展开原始定义，包括对全部二项式系数取最小宽度，再限制互素下标。`Growth.first_width` 证明构造出的行上这个最小宽度等于 n−P。`Growth.baseline_dvd` 证明 np 整除 G(n)。两者都在 `Growth/Width.lean`，不需假设一般的宽度公式或原论文的渐近定理。
- `Growth.unbounded` 依次量化素数 q、正整数 T 和自然数 B，随后给出 n>B。见 `Growth.Witness` 的全部条件，包括所有内部互素下标的赋值下界 T+2。`Growth.infinitely_many` 给出固定 q,T 的无穷性。`Growth.unbounded_excess` 用整数减法直接写出原题超额下界。无需另加任何数学假设。
- `tools/Match.lean` 的 `Audit.literal` 把最大素数幂、严格中心带、互素、二项式系数、有限集最大公约数、素因子指数与整数减法写成基础库表达式，只用一次原定理的直接应用通过定义相等性检查。日志为 `logs/match.log`。这条额外的题面核对在 Lean 中独立运行，未计入四个根定理的导出。
- 严格核对了中心带非空、G(n)>0、G(n)≠np、非素数幂和排除 2^r+2。所有下标在自然数中，因 P≤n，满足 n−P<k<P 的整数自动为正。任何合法的最大素数幂表示均适用，且已证明表示存在。
- `logs/growth-build.log` 记录全量编译、结构引理、题面匹配与内核回放。`logs/growth-axioms.log` 给出根定理与实际公理。`logs/growth-replay.log` 为编译日志的回放部分。`tools/ReplayGrowth.lean` 从 20 项外部直接导入建立无项目声明的基线，沿 17 个项目模块逐一回放，核对完整名称、类型和证明或定义值。跳过的 11 项都是编译产生的 partial 辅助实现，逐项列在日志中。此步不回放 Mathlib 全库。
- `tools/check-nanoda-growth.sh` 仅导出上列四个根定理的传递依赖闭包。`logs/growth-nanoda.log` 记录导出文件校验和与独立 Rust 检查器的输出。`tools/nanoda-growth.json` 规定未列出的公理一律报错。四个根定理均只依赖 `propext`、`Classical.choice`、`Quot.sound`，无项目公理、证明占位、`native_decide` 或 `Lean.trustCompiler`。加强证明不读取原来的 JSON 证书。数学存在性由一般的有限列表归纳给出，未限制 q、T 或 B 的大小。
- `logs/growth-clean.log` 是在没有任何项目 .olean 的新目录中运行 `tools/reproduce.sh` 的原始总日志。第三方 Lean 库使用缓存。`logs/growth-export.log` 为标准库 Python 的额外审计，沿导出数据的类型和定义值追踪依赖，核对 11,572 个可达声明、三项公理和关键引理。独立类型检查由 Nanoda 完成。数学库的 Kummer 定理和 Plünnecke–Ruzsa 不等式都出现在实际依赖闭包中。
- 信任边界包括 Lean 内核、运行程序的编译器与硬件。Nanoda 另行核对导出的证明，仍依赖导出器忠实传送、检查器自身的实现及其编译和运行环境。打印配置隐藏证明正文，输出的下划线不代表证明缺口。独立检查与题意核对各有其作用，均不能替代同行评审。

英文论文及 LaTeX 源文件为 `report/Unbounded.pdf` 和 `report/Unbounded.tex`。参考 `REPRODUCE.md` 固定外部依赖、导出器及检查器版本后，可在包根目录一次运行

    lake env bash tools/reproduce.sh

仅验证加强定理与 Lean 内核时运行 `lake env bash tools/check-growth.sh` 即可。附带的导出校验和对应当前核验版本。正式统计以这批含最小宽度证明的最终原始日志为准，旧的中间检查点不累加。

# 第五题 · 显式反例族的核验与复现

2026-12-28。原始中文证明见 report/Binary.md，第 1 节的参数与论文第 2、3、8、11 页对应。请区分主命题与同文已有人解出的其他问题。

## 结论

对每个自然数 t，包括 0，令 n 为报告中的六幂之和加 2。此时 n 严格递增，非素数幂，非 2^r+2，且 2 恰好整除 n 一次。无论 n 的最大素数幂表示成哪一个 P=p^e，中心带内都有互素下标 n/2−2，G(n)>0，32 | G(n)，v₂(G(n))≥v₂(np)+3。故最后一问为否。还证明了更强的整除性，对所有 1<k<n−1 且 gcd(n,k)=1 的下标都有 32 | C(n,k)。

## 核验

- Lean 4.24.0，Mathlib v4.24.0。真实使用 Nat.choose 和自然数的素因子指数，精确定义最大素数幂、严格中心带及有限集 gcd。Lean 证明独立使用逐层切割二进制余数的方法。见 Chung.lean 五个导出定理和 Chung/Band.lean 的定义。
- 使用 decide +kernel 计算覆盖条件，没有 native_decide、sorry、用户公理或 Lean.trustCompiler。五个导出定理依赖 propext、Classical.choice、Quot.sound。Lean 自身内核及运行它的程序和硬件仍是实现层信任边界。
- Lean.Environment.replay 在只含外部导入的环境中回放项目声明。安全声明 170 条通过，5 条不安全或部分定义由回放接口排除，未引入项目公理。此操作没有重放 Mathlib 全库。
- lean4export v4.24.0（f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd）导出五项主结果的依赖闭包。独立 Rust 检查器 Nanoda 0.4.33（7aa17cf6d5aca6a298db935f5a317076db2d1e25）在三公理白名单下检查 7407 条声明，零错误。Nanoda 的输出下划线是隐藏证明项的打印选项，非证明占位符。它仍依赖导出器忠实传送题面和证明，以及其自身的实现、Rust 编译器与硬件。
- 论文未获同行评审。通过证明检查不能代替原始题意核对或学术查重。

## 复现

解压后在项目根目录运行。最短数学审计仅需 Python 3.10 或更高版本。

    python3 tools/verify.py

已安装 elan 并准备好网络的环境中，可用以下命令完整重建。USE_FRO_CACHE=1 指向 Mathlib 自带的另一公共缓存。默认缓存可达时也可不设置。

    MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
    USE_FRO_CACHE=1 bash tools/get-cache.sh
    lake env bash tools/check.sh

安装好上述提交的 leanprover/lean4export（lake build）与 ammkrn/nanoda_lib（cargo build --release --locked），把二进制加入 PATH 或分别设置 LEAN4EXPORT 和 NANODA 的绝对路径，再运行

    lake env bash tools/check-nanoda.sh

tools/generate_lean.py 从 JSON 取 6 个基指数、公共步长和模数周期对，按降序输出 Chung/Data.lean。Lean 计算候选表和实际模幂，并自行检查全部覆盖，不以生成器正确性为前提。搜索器的依赖只涉及重新发现证书，绝不参与推理。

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
