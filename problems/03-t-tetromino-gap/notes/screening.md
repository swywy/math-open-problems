# 候选原文、已有解答和未决边界

检索日期 2026-12-27。筛选包括三个来源，分别涉及初等数论、排列组合、离散几何。下列“未检到”仅指可访问的公开索引结果，不是首创性证明。

1. Joshua Zelinsky, [Must a Primitive Non-Deficient Number Always Have a Small Component?](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.pdf)，JIS 29 (2026), 26.4.3，§3 第 9–10 页，猜想 10。设 R 为 n 的不同素因子之积，B 中的 n 对每一恰整除的素幂 p^a 都有 p^(a+1)<2R，C 为本原非亏数集。原问 (B∩C)(x)/B(x) 是否趋于 0。该问题已有 [trureturing 的解答记录](https://www.trureturing.org/research/zelinsky-2026-radical-component-density/) 和 [蓝图](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Arith/Abundancy/ZelinskyRadicalComponentConjectures.html)。本次排除，无意鉴定该项目的全部证明，也不能据此说论文猜想 1 已解决。
2. Aurora Hiveley, [Experimenting with Permutation Wordle](https://cs.uwaterloo.ca/journals/JIS/VOL29/Hiveley/hive4.pdf)，JIS 29 (2026), 26.1.7，猜想 1，循环移位最小化平均猜测次数。Kutin、Smithline、Vatter 在 [arXiv:2609.01874](https://arxiv.org/pdf/2609.01874) 定理 10、11 及推论 12 已给出更强结果，允许任意词作为猜测且循环移位本身每次仍为排列，平均数 (n+1)/2。排除。没有把其他严格系数不等式等同于该期望命题。
3. Robert Hochberg, [The gap number of the T-tetromino](https://arxiv.org/abs/1403.6730)，2014 预印本及 2015 期刊版，题目定位见正文。原文已知有界余项、最优斜率与周期铺砌片段。未检出四个精确余项的完整证明。2024 年 Torres 与 Vallejo 的 [全文](https://scienggj.org/2024/SciEnggJ%202024-vol17-no01-p128-133-Torres%20and%20Vallejo.pdf) 第 132 页定理 8 及讨论仍留下 G=5 或 6。该文第 129 页提及小奇宽条带发散。另查 [A256535](https://oeis.org/A256535) 的正方形、[有重力消行的动态版本](https://github.com/KJH-code/tetris-dynamic-tilings)、[A355477](https://oeis.org/A355477) 的斜四连块，均不作为本题新解。斜四连块在奇数阶方形的计数已见 OEIS，不能再将其上极限无界算作新成果。

公开 AI 查重包括关键词与 GPT、Lean、AI，以及站点限定 github.com、trureturing.org、the-omega-institute.github.io、rainwangphy.github.io、mathoverflow.net、openai.com。结果中有动态俄罗斯方块和不同砖形的工作，未检出此处四个静态条带余项的公开同解。搜索引擎有抓取、时效、语种和关键词召回限制，未遍历全网，亦未使用付费数据库。

本地只对照原文，不在包中再分发论文。下载的预印本 v2 SHA-256 为 4a76825c3f9a4174defbc36babf266f7f50330534ce01081dcc64fe7565714e0，2024 论文为 df8a6e349b2d80be420b36ab3f4e0548ecb5bcd1f247a9cc16226b64eef2d3af。
