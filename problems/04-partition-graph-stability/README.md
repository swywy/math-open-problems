# Staircase · 猜想 6.1

逐项形式化 Fedor B. Lyudogovskiy, *Degree Maximizers near a Staircase in the Partition Graph*, [arXiv:2612.35794v1, §6, p.6](https://arxiv.org/pdf/2612.35794v1#page=6) 的两项图同构结论与两项端点边数差公式。未投稿，未经过同行评审，首创性有待外界验证。

## 复现

Lean 4.24.0，Mathlib v4.24.0。在有 elan、git、bash 和网络的环境解压后进本目录运行以下命令。先获取依赖。已有相同版本的 Mathlib 环境也可以直接设置 LEAN_PATH 后运行 bash check.sh 与 python3 checks/direct.py。

```sh
lake update
lake exe cache get Mathlib.Combinatorics.Young.YoungDiagram Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Data.Finite.Card Mathlib.Data.Set.Card Mathlib.Data.Nat.Sqrt Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.SymmDiff Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake env bash check.sh
python3 checks/direct.py
```

每次 check.sh 都在全新目录编译本项目声明。生产代码没有占位证明、自设公理和原生决策。Audit.lean 打印原定义、实际命题以及公理依赖。查看 evidence/ 文件夹的编译与检查记录。下载的 Lean 工具链、Mathlib 和其他第三方软件不包含在压缩包中。

## 阅读路线

* doc/证明.md 为中文手工证明。证据说明.md 记录候选筛查、原始来源和查重边界。
* Staircase/Geometry.lean 使用 Mathlib 的 YoungDiagram 与正行长列表定义 d，以格集对称差定义 D。Assembly 与 Coordinates 在这一模型中从头证明阶梯坐标和唯一性。
* Staircase/Vertices.lean 定义原图 H、顶点 V 和无向边数 edges，证明标号双射及平移双射。
* Staircase/Classification.lean 证明非基准边的并集定理，Stability 给出两个全称图同构。
* Staircase/Counting.lean 连接 Mathlib 无向边集和有向邻接对。Deletions 证明所有端点子图的顶点穷尽性，BlockCount 扣除对角线与两条有向路径的双向计数。
* Staircase/Result.lean 含加法等式与完整合取定理 Staircase.conjecture_6_1。Arithmetic 为参数范围、平移和端点刻画。

## 额外核验

本地用官方发布的 Lean 4.24.0 Linux 二进制和 Mathlib v4.24.0 的源码、依赖清单及官方编译缓存，设置 LEAN_PATH 后运行 check.sh。该脚本使用新输出目录，将警告视为错误，编译所有证明、Audit.lean 及 Specification.lean，并调用 Replay.lean 将主定理依赖从空内核重建。Lean 的提交为 797c613eb9b6d4ec95db23e3e00af9ac6657f24b，Mathlib 的提交为 f897ebcf72cd16f89ab4577d0c826cd14afaafc7。源码 zip 中不含本项目的 .olean 缓存。

独立核验可以直接使用本包的证明导出。准备 [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) 0.4.33，使用该提交的 Cargo.lock。本次使用 Rust 1.90.0。原始导出的 SHA-256 为 53915e37f504f7c2e213ce764ad5746fc59c91b2358fa80851f3491f13c2bf89。NDJSON 压缩文件解压后有 37,095,365 字节。checks/nanoda.json 只放行三条实际公理，未列入 Lean.trustCompiler。

```sh
# 在 Nanoda 源码目录
cargo build --release --locked
# 回到本包根目录，替换为刚编译的程序绝对路径
python3 checks/run_nanoda.py /path/to/nanoda_lib/target/release/nanoda_bin
```

测试程序先核验原始证明，然后在内存中做两次负对照。将末条声明的证明项替换为命题本身，或从白名单去掉 Classical.choice，两次都必须被拒绝。日志中的预期拒绝与正常证明的成功输出分列在 evidence/negative_controls.log 和 evidence/nanoda.log。

另可从 [lean4export v4.24.0](https://github.com/leanprover/lean4export/tree/f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd) 的目录运行 lake build，随后回到本包根目录重新导出并按字节比较。

```sh
LEAN4EXPORT=/path/to/lean4export/.lake/build/bin/lean4export lake env bash check.sh
```

平时不指定 LEAN4EXPORT 也会进行内核回放。check.sh 会保留自己的 .rebuild.* 目录用于复查。校验包内所有列入清单的文件可在解压目录中运行 sha256sum -c SHA256SUMS。

## 三条计算路线

运行 bash checks/validate.sh 直接复算所有数值，依赖 Python 3.10+ 的标准库与支持 C++17 的 g++。小规模直接枚举、独立邻接计数和生成函数程序互不调用。前两个程序生成无向边的方法不同。第三个程序依赖稳定结构定理，但不依赖前两个程序的枚举过程。所有有限检验均为交叉检查。

* checks/direct.py 对 27 次参数输入枚举全部划分，逐格求对称差。其中乘积族 h=0 包含补充的 q=0。
* checks/independent.cpp 从正行长与重复次数构建，每次删一格并添一格，按原始不同正行长数筛选，计算所有邻居。对每个 h 从 0 到 16，分别比较平方、乘积两族的最小合法 k、稳定阈值及其后两步。h≤14 时把标号按完全字符串精确排序，并比较整套边。h=0 的乘积族前两档均为 k=1。evidence/independent.csv 记录全部 34 行数据。计数总量是按运行次数累加，不去重。
* checks/series.py 用两套整数算法计算四元划分图的边数，再与上面 34 行的顶点数、边数全量比对。h=17 至 50 仅作级数及标记动态规划的比较。该附加推导见中文报告，未作 Lean 形式化。

## 中文报告

doc/研究报告.pdf 是八页带图的手工证明和核验说明。doc/证明.md 是可独立阅读的文字版。doc/report.py 与 doc/fonts.py 为可选的排版源码，数学验证无需安装其依赖。测试环境为 Python 3.12、ReportLab 4.4.9、Matplotlib 3.10.8、FontTools 4.61.1。准备好这些 Python 包后，以下命令下载并校验固定版本的两份 Google Fonts 字体，实例化字重，重排报告。若已有这两份可变字体，可预存为 .fonts/NotoSansSC.ttf 与 .fonts/NotoSerifSC.ttf 进行离线重建。

~~~sh
python3 doc/fonts.py .fonts
python3 doc/report.py .fonts .report.pdf
python3 checks/report_audit.py .report.pdf
~~~

最后一行仅用于检查页数、书签、文字与链接，依赖 pypdf 6.21.4。它不能代替肉眼检查版式。数学命题的核验分别由 check.sh 与 checks/run_nanoda.py 完成。不同平台的字体子集及 PDF 序列化字节可能不同。
