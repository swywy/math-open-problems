# 《Dominion on Grids》猜想 1 的证明与可复核证书

**结论**　以 γ 表示支配集的最小基数，以 ζ 表示恰好达到该基数的不同顶点子集个数。对每个整数 k≥1，普通矩形网格有以下精确结果。

| 网格 | γ | ζ |
|---|---|---|
| 5 × (5k+1) | 6k+2 | k=1 时 13，k≥2 时 8 |
| 6 × (7k+1) | 10k+2 | 2 |
| 7 × (3k+1) | 5k+2 | 2 |

[Su 等原文 §3 猜想 1(a)–(c)](https://www.mdpi.com/2227-7390/12/21/3408#sec3-mathematics-12-03408) 问的是上表最后一列。计数保留坐标，不按旋转或镜像合并。公开检索未见同题完整解答，优先权未经确认，未经过同行评审。没有对外发布。

## 从哪里开始

- [中文证明](notes/proof.md) 包括逐列归纳、六个活状态固定点、所有解的拼接构造和 Lean 主证明的分层不等式。
- [研究日志](notes/log.md) 记录选题、试错、验证与未决点。[查重记录](notes/literature.md) 列出论文、数据库、已知 AI 辅助工作和检索局限。
- [原始形式化陈述输出](data/statements.log) 和 [干净构建及内核回放日志](data/lean.log) 是实际运行结果。
- 最短的独立检查在 [verify.py](verify.py)。它不读取数据文件，可单独复制。程序验证有限表等式，等式对所有后续长度的推理见中文证明第 2 节。

## 快速复核

在解压后的 research 目录运行。Python 3.10 及以上，仅需标准库。

```sh
python3 verify.py
python3 verify_bounds.py
python3 verify_active.py
python3 -m unittest discover -s tests -v
python3 -m src.lean_data
python3 -m src.blocks 5 1
```

第一条核对双列整表和所有短长度。第二条用行集合计算局部证书。第三条重算未截断的六个固定点，宽 7 的原始双列版较慢。第四条运行测试。第五条重新生成三个内核证书并逐字比较。最后一条列出 5×6 的 13 个解，其中一个数字串表示该列的全部行号，例如 13 表示第 1 和第 3 行。源码中的整数掩码则以最低位对应第 1 行。

## Lean 形式化

使用 [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0)，本次提交标识 6caaee842e94。仅依赖 Lean 自带标准库，无需 Mathlib。请使用本地已安装的对应版本。也可给检查命令加上 --lean /绝对路径/bin/lean。下列命令按需要选一条，不必都执行。

```sh
python3 formal/check.py
python3 formal/check.py --replay --statements
python3 formal/check.py --replay --statements --periodic
```

第一条在空的临时构建目录核验全部主定理。第二条还按直接导入关系逐模块回放证明，打印坐标语义及公理。第三条再检查独立的周期路线。原日志中构建与回放使用 --replay --periodic，打印陈述另行使用 Statement.lean 完成。构建使用单线程和较大的栈，需要几分钟。源码包不含预编译文件。回放采用 Lean 自带的内核，不能视作第二套内核。

| 范围 | 文件和目标 | 信任范围 |
|---|---|---|
| 坐标版原题 | formal/Coordinates.lean，Grid.Coordinates.conjecture1 | 仅 propext、Classical.choice、Quot.sound |
| 三式与分类 | formal/Proof.lean，Grid.conjecture1、Grid.classification5/6/7 | 同上 |
| 另一条整表周期证明 | formal/ViaPeriodic.lean，Grid.Periodic.conjecture1 | 另外使用 Lean.ofReduceBool |
| 六个固定点 | verify_active.py，data/active.log | Python 精确整数复核 |

主路线的依赖从 Grid、Paths 的网格语义出发。Glue、Blocks 给出达到上界的互异解。Energy、Scan、Reflection 和 Numbers、Steps 三组文件验证有限不等式及全部长度的归纳。具体标签由 Python 建议，Lean 以 decide +kernel 检查。Proof 合并上下界，Coordinates 则证明与坐标子集定义等价。主路线不导入使用 native_decide 的文件。

## 复算与数据

```sh
python3 -m src.frontier
python3 -m src.potentials
python3 -m src.direct
```

输出分别对应 data/tables.jsonl、data/potentials.json、data/direct.log。所有验证器只在本机计算。程序发现不一致会以异常或非零状态退出。额外验证的可选项目见各自说明。

## 全长度附录与整包复核

[11 页中文报告](output/pdf/dominion.pdf) 的第 8 至 10 页处理同样三个宽度在任意正长度下的计数。第 9 页给出全部 15 个分式，包括各分子和分母。附加内容不作为原猜想主定理的前提。

- [Functions.lean](formal/Functions.lean) 中的 Grid.Exact.fifteen 对每一行证明分母常数项为 1，并对所有非负整数 j 证明分母乘精确计数级数的 j 次系数等于分子相应系数。Grid.Exact.zeta_spec 把计数连接到真实坐标子集。具体三项有限计算使用 native_decide。实际结果见 [lean_series.log](data/lean_series.log)，计算依赖还包括 Lean.ofReduceBool。
- verify_series.py 以双列状态及有理多项式运算重新检查整表关系、交叉乘积和互素性。verify_extra.py 检查相位图、强连通分量、首次到达路径和有理区间。解析渐近推导见报告。互素性、根区间和强连通分量的结论没有纳入 Lean 定理。
- [完整研究日志](notes/log.md) 记录了附加证明的失败尝试、修正和实际编译。三份候选生成程序均可重跑，产物本身不作为未经检查的 Lean 假设。

以下命令择需使用。第一条运行 21 组测试、所有独立整数检查和生成文件比对。第二条额外调用正式 Lean 检查、模块回放、周期和级数证明。可在 --lean 后指定 Lean 可执行文件的绝对路径。仅需核验主定理时可直接执行前面的 formal/check.py 命令。

```sh
python3 reproduce.py
python3 reproduce.py --lean
python3 formal/check.py --replay --statements --periodic --series
```

压缩包中的 SHA256SUMS 覆盖除清单本身外的所有交付文件。reproduce.py 先核对哈希，适合在新解压的目录中运行。工作副本若主动修改了源码，可直接运行各个验证器。

要重排报告，请运行 python3 report/build.py。排版需要本机有 XeLaTeX、Noto Serif CJK SC、Noto Sans CJK SC、DejaVu Sans、DejaVu Sans Mono、Python 的 ReportLab 和 pypdf。已用 Python 3.12.14、ReportLab 4.4.9 和 pypdf 6.21.4 构建。DejaVu TrueType 字体目录可通过 DEJAVU_DIR 指定。排版程序不联网。网格图来自真实解，分式表和增长图来自 data/series.json。
