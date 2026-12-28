# 每棵树都有边差和恰为 n(n−1)/2 的标号

中文研究稿与可复核证明，2026-12-27。

**问题已得到肯定答案。** 给定任意 \(n\) 个顶点的有限树 \(T\)，存在双射 \(\sigma:V(T)\to\{1,\ldots,n\}\)，使每条无向边只计一次时

\[
\sum_{\{u,v\}\in E(T)}|\sigma(u)-\sigma(v)|=\binom n2.
\]

这回答了 Meiping Xu 的 [2026 年论文第 7 节第 14 页](https://www.mdpi.com/2227-7390/14/23/4367#sec7-mathematics-14-04367) 所提的 **Sum-existence intermediate proposition**。没有边长互异的要求。本文未解决优美树猜想。检索截止日未见同题完整解答，不保证首创或优先权，研究稿未经同行评议。

先读 `output/pdf/xu-tree-sum-zh.pdf`。第 2 至 9 节是任意规模的证明，第 10 节有曾导致出错的 13 点反例，第 11 至 13 节介绍形式化边界、实验和文献。早期试探保留在 `notes/research.md`，以最终报告和 Lean 文件为准。外部资料和选题说明见 `notes/literature.md`。

## 从哪里开始

在解压出的 `xu-tree-sum` 目录运行以下命令，环境为 Bash 和 Python 3.9 以上。本次实测 Python 3.12.14。请不要用 `python -O`。第一行用于 Linux 的完整性检查，macOS 可用 `shasum -a 256 -c SHA256SUMS`。

```bash
sha256sum -c SHA256SUMS
bash checks/smoke.sh
```

快速检查只用标准库和常用命令，它核对报告算例、独立验证器、部分程序实验、日志与导出记录。**若要验证数学证明，执行下文的 Lean 或 Nanoda 路线。** 这两条路线相互独立地检查同一套形式证明，均无需先跑数百万个小树实验。

| 想做的事 | 命令或入口 | 前提 |
| --- | --- | --- |
| 对照最直接的定理陈述 | `formal/Literal.lean` | 闭区间上的双射、整数绝对差 |
| 构造并验算一棵树 | `python3 experiments/construct.py < examples/thirteen.json \| python3 experiments/verify.py` | Python 标准库 |
| 从源码检查、审计、完整内核回放 | `bash checks/lean.sh` | Lean 4.28.0、Lake、Git、Python |
| 独立核验随包的证明导出 | `bash checks/external.sh` | Nanoda、Python、gzip |
| 检查日志与正文对应 | `python3 checks/consistency.py --pdf` | Python、pypdf |
| 对照各分支的真实输入输出 | `logs/examples-full.json` | 17 个执行标记，样例有重叠 |

## 路线一　Lean 构建和内核回放

安装 [Elan](https://github.com/leanprover/elan) 后，让 `lean`、`lake` 可用。若已有官方 Lean 4.28.0 发行版，可直接将其 `bin` 放在 PATH 首位。首次构建需要从 GitHub 获取依赖或已有相同版本的本地依赖。压缩包不含 Mathlib 的构建目录。

```bash
bash checks/lean.sh
```

脚本进入 `formal`，按 `lean-toolchain` 和 `lake-manifest.json` 构建。它设置 `MATHLIB_NO_CACHE_ON_UPDATE=1`，没有预编译缓存时会从源码构建，首次耗时和磁盘占用较大。默认 `LEAN_NUM_THREADS=2`。不必运行 `lake update`。首次运行若需检查进度，可用 `bash checks/lean.sh --modules-only` 跳过最后的空环境回放。两次运行可复用相同的构建产物。

脚本依次进行下列检查。

1. `lake build Xu Literal` 编译项目，`lake env lean -DwarningAsError=true Audit.lean` 打印最终陈述、关键定义与公理。
2. `checks/all_axioms.py` 对固定源码布局做禁用项筛查，按显式名称对 16 个证明文件中的 157 个定义、结构与定理逐一发出 `#print axioms`。文本筛查只能辅助检查。最终依赖以 Lean 打印的公理和外部导出的逻辑声明为准。
3. `lake env leanchecker -v Xu Literal` 在各模块的导入环境回放项目声明。
4. `lake env leanchecker --fresh -v Literal` 在空环境回放 `Literal` 与导入的逻辑声明。按 [LeanChecker 源码](https://github.com/leanprover/lean4/blob/v4.28.0/src/LeanChecker/Replay.lean) 的实现，会跳过 `unsafe` 和 `partial` 声明，归纳类型的构造子和递归器通过与重新生成的结果比较进行检查。项目证明文件中没有这两类被跳过的声明。此工具重用 Lean 内核。

`logs/lean.log` 的实际输出节选如下。

```text
Build completed successfully (1270 jobs).
'Xu.sum_existence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Literal.question' depends on axioms: [propext, Classical.choice, Quot.sound]
Screened 16 proof files; 157 explicit declaration names
PASS: replay from imports
replaying Literal with --fresh
PASS: fresh replay of Literal including its imports
```

没有 `sorry`、`sorryAx`、`admit`、`native_decide`、自设公理或 `Lean.trustCompiler` 依赖。普通 `by decide` 可由内核归约，例如 `Xu.tri_eq` 用它证明 \(0<2\)。本项目使用经典选择以及 Lean 的命题外延与商公理，不声称完全无公理。形式证明给出存在性，Python 构造器是手写实现，未从证明项自动提取，亦未在 Lean 中验证其代码。

## 路线二　用独立的 Rust 检查器验证证明

无需 Lean 或 Mathlib 即可检查已分发的导出。首次从源码取得检查器需要 Git 和 Cargo，可使用 Rust 1.94.0，本次实测此版本。已安装相同 Nanoda 时可以跳过第一行，并把第二行的 `NANODA` 改为实际路径。

```bash
bash checks/tool.sh nanoda
export NANODA="$PWD/.tools/nanoda/target/release/nanoda_bin"
bash checks/external.sh
```

`checks/tool.sh` 获取 [Nanoda 0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) 的固定提交，以 `cargo build --locked --release` 构建。`checks/external.sh` 先清点导出内容，再执行 Rust 类型检查。所有公理必须在 `checks/nanoda.json` 的三项允许清单内。打印时省略了证明项本体，输出中的下划线由打印配置产生，检查器读取的是完整证明。

`logs/external.log` 的实际输出节选如下。

```text
theorem records ['Literal.question', 'Xu.sum_existence']
axiom records ['Classical.choice', 'Quot.sound', 'propext']
Checked 10055 declarations with no errors
PASS: independent type check
incorrect proof of Literal.question exit 101
intact proof with Classical.choice disallowed exit 1
PASS: both negative controls rejected
```

后两次失败均为有意设置的对照。第一项仅把临时文件里第二条定理的证明替换为其自身的命题，触发类型不匹配。第二项对原始证明收紧允许公理清单。两项都必须被拒绝，脚本才会成功。对照试验会在系统临时目录展开约 49 MB 文件。要单独复核原始导出，可以执行 `gzip -dc proof/trees.ndjson.gz | "$NANODA" checks/nanoda.json`。

### 从源码重新导出并比对

先执行路线一的构建，另安装同版本的 [lean4export](https://github.com/leanprover/lean4export/tree/d065b0009aed0520e9e99752847a33b337661690)。下列命令里的 `regen.ndjson.gz` 须为新路径，以免覆盖已有文件。以下两次通过进程替换进行的流式解压适用于 Bash。

```bash
bash checks/tool.sh lean4export
export LEAN4EXPORT="$PWD/.tools/lean4export/.lake/build/bin/lean4export"
bash checks/export.sh regen.ndjson.gz
cmp <(gzip -dc proof/trees.ndjson.gz) <(gzip -dc regen.ndjson.gz)
bash checks/external.sh regen.ndjson.gz
```

`proof/NOTICE.md` 记录来源与指纹。导出格式 3.1.0 的 938,993 行还包含名字、宇宙层级与表达式等数据。Nanoda 检查了 10,055 个声明。两次本机从项目源码构建时，解压后逐字节一致。若环境或工具版本不同，先核实工具链、陈述和实际类型检查结果，不宜仅以文件散列判断证明正确性。

外部检查器与 Lean 内核是两个实现，共用 Lean 生成的导出所描述的定义、类型与证明。它们不自动判断自然语言解读或首创性。请将 `logs/lean.log` 和 `logs/external.log` 打印的陈述与 [论文原题](https://doi.org/10.3390/math14234367) 对照。

## 形式化导航

| 报告段落 | `formal/` 下的文件 | 主要工作 |
| --- | --- | --- |
| 第 2 节 | `Xu/Edges.lean`、`Xu/Swap.lean` | 从无向边到定向相邻对的双射，证明带符号展开和交换修正 |
| 第 3、4 节 | `Xu/Rank.lean`、`Xu/Modular.lean`、`Xu/Spacing.lean` | 权重、位置和、循环移位、除公因数、平移界 |
| 第 5、6 节 | `Xu/Join.lean`、`Xu/TwoSides.lean` | 两侧均有叶的删块归纳和端点处理 |
| 第 7 节 | `Xu/Uniform.lean` | 均为 1 的第一侧，后缀平移与单叶修正 |
| 第 8 节 | `Xu/Bounds.lean`、`Xu/Congruent.lean` | 同余相容时的两向空间界与位置选择 |
| 第 9 节 | `Xu/ParityBounds.lean`、`Xu/Parity.lean` | 奇偶障碍、补偿距离和不越界证明 |
| 返回图结构 | `Xu/Slots.lean`、`Xu/Moves.lean` | 补叶、指定邻点、区块交换和分支穷尽 |
| 最终命题 | `Xu.lean`、`Literal.lean` | 一点树和一般树，最后转换为不含项目自定义符号的陈述 |
| 审计 | `Audit.lean` | 导入上列定理、显示类型与公理，本文件不参与证明 |

`Xu.sum_existence` 以 `Set.BijOn` 表达全体顶点到整数闭区间的双射。`Xu.edgeDiff` 使用 `Sym2.lift` 和 `Nat.dist`。`Literal.question` 直接使用 `Equiv` 和 `Int.natAbs`，由同一证明转换得到，提供第二种核对陈述的方式。两者均只要求底层类型有限且 `G.IsTree`，没有外加的数值上界、二分部大小或整除条件。

## 构造程序与独立验证器

```bash
python3 experiments/construct.py < examples/thirteen.json > demo.json
python3 experiments/verify.py < demo.json
python3 checks/illustrations.py
```

输入 JSON 含 `n` 和 `edges`。顶点编号为 \(0,\ldots,n-1\)，每条边给出两个端点。输出 `labels[i]` 是顶点 \(i\) 在 \(1,\ldots,n\) 中的标号。`branch` 是调试信息。单顶点输入可写作 `{"n":1,"edges":[]}`。独立验证器 `verify.py` 不导入构造器，不使用分支信息。它检查树结构、双射、直接距离和、跨切口计数四项。例子的实测输出为

```text
PASS n=13 edges=12 S_direct=S_cuts=78
```

`checks/illustrations.py` 另外复算了七点树的 288 个整块排列、交换位置错误的 13 点对照、九点奇偶修正和正文中的数值例子。完整输出在 `logs/illustrations.log`。

## 有限实验与失败路线

除 `--trees` 外，数值实验只用 Python 标准库。以下指令假定已在要使用的 Python 环境中安装 NetworkX 3.5。建议使用 Python 3.12 或兼容版本。跑全量实验前可先执行第二行的较小测试。

```bash
python3 -m pip install networkx==3.5
python3 -u experiments/test.py --degrees 22 --modules 6 --trees 14 --random 1200 --examples pilot.json
python3 -u experiments/test.py --degrees 32 --modules 10 --trees 20 --random 10000 --examples full.json
python3 experiments/partitions.py
```

每次测试固定随机种子 20261227。原始输出为 `logs/tests-pilot.log`、`logs/tests-full.log`、`logs/exploration.txt`。全量分支样例为 `logs/examples-full.json`。各分支标记可能同时出现在同一棵树的轨迹里。

- 全量运行在 1 到 20 点的 1,346,024 棵无标号树上逐棵验证。生成器为 NetworkX。`tree_inventory.py` 求各阶参考计数并用树中心的规范括号码排重。另对 2 到 32 点的 835,242 对二分部权分拆各构造一个实现。较小的二分部排在前，点数相同时两种次序都保留。
- 对模数 1 到 10，检查 \(m+1\) 个剩余类的所有多重集和每个相容目标，共 2,174,501 项，另加 5,000 项随机模排列。还检查了 10,000 棵随机树及逐边细分的树，以及 10,000 点的路、星和随机树各一棵。验证器拒绝全部 11 个损坏证书。
- `partitions.py` 用位集列举在两侧分别排完的限制下，两个位置和可达集合是否相交。它省去含单点二分部的星。输出中的失败计数只针对这种受限排法，第二列是输入对数，第三列是二者无交集的对数。`nonconst` 表示两侧都非常值，`both leaves` 表示两侧均含零。此项探索曾促成对交换公式的修正。
- 有限实验不承担全称证明。报告和 `formal/` 的逻辑推导不读这些结果。

## 重建中文报告

使用 XeLaTeX、xeCJK、Latin Modern、Noto Serif/Sans/Mono CJK SC、tcolorbox 与常见 LaTeX 数学宏包。Debian/Ubuntu 可通过 `texlive-xetex`、`texlive-lang-chinese`、`texlive-latex-extra`、`lmodern` 和 `fonts-noto-cjk` 等系统包提供。矢量插图由 ReportLab 脚本生成。若只读报告，无需安装排版环境。

```bash
python3 -m pip install reportlab==4.4.9 pypdf==6.21.4
python3 checks/consistency.py --pdf
bash report/build.sh ../rebuilt-pdf
```

构建脚本从 `report/` 解析相对输出路径。上面的命令写到项目下的 `rebuilt-pdf/`。省略参数则重建 `output/pdf/` 中的 PDF。不同字体或 TeX 版本可能改变分页和文件指纹，建议先将重建结果放在另一目录。`SHA256SUMS` 对应交付时的原文件。
