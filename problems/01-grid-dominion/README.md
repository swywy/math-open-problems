# 01 · 网格支配集 / Dominion on Grids

[原论文 §3、猜想1](https://www.mdpi.com/2227-7390/12/21/3408#sec3-mathematics-12-03408)。三条全称公式及最小支配集基数全部由有限状态递推证明。

- [完整英文数学证明](PROOF.md)：精确状态递推、全状态成本漂移与最优路径计数的不变闭包归纳。
- `verify.py`：无第三方库的独立整数复核。
- `verification.log`：本次实际复算日志。

运行 `python3 verify.py`（勿用 `-O`）。这是重新构建并独立复算的完整证明，不只是有限样例。

**已恢复原始档案：** [学术英文主稿](PROOF-EN.md) · [原始 Lean 源码、证书和复现说明](original/README.md) · [原始 PDF](original/output/pdf/dominion.pdf)。其67项SHA清单已核对通过，现有档案记录的472条安全声明回放结果与原独立证书明确区分；本次归档未重新运行 Lean。
