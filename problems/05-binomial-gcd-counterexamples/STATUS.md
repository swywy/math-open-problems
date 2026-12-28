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
