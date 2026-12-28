# 选题和文献核对

核对日期为 2026 年 12 月 27 日 UTC。书目链接均指向外部公开资料。未联系作者、投稿、开 issue 或将证明发布到公开仓库。以下资料只用于核题、比较范围和追踪已有结果，证明无需假设任何网页主张的正确性。

## 四项候选

### 1　生成树打包的极值图

Qinglin Wang、Yingzhi Tian，[Extremal graphs with no subgraph admitting \(k+1\) edge-disjoint spanning trees](https://arxiv.org/abs/2606.28198v1)，第 11 页猜想 1。对于 \(k\ge1,\ n\ge2k+2\) 的 \(\tau_k\)-极大图，询问是否必有 \((k+1)(n-1)-1\) 条边。这里极大指图的每个子图都没有 \(k+1\) 棵边不交的生成树，但添任一缺边后存在这样的子图。

以题名、作者及树打包关键词交叉查找，已有[公开短证](https://himbodhisattva.com/blog/wang-tian-tree-packing-conjecture/)。网页注明证明主要由 GPT-5.6-sol 撰写。即便论文未更新，引起问题的准确猜想已经有可读的解答主张，故排除。

### 2　冠偏序对应序多面体的面数列

Teemu Lundström、Leonardo Saud Maia Leite，[Order polytopes of crown posets](https://arxiv.org/abs/2504.05123v3)，早期版本猜想 3.7 涉及 \(f\) 向量的对数凹性。[第 4 版说明](https://arxiv.org/abs/2504.05123v4) 明确表示新增第 3.1 和 3.2 节解决了旧猜想。核对了[第 5 版](https://arxiv.org/abs/2504.05123v5)的论文和摘要。另有 [TrureTuring 仓库记录](https://github.com/the-omega-institute/trureturing/issues/8670)。依据作者后续版本排除，无需将 GitHub 上的问题条目视作一个经过核验的证明。

### 3　无穿孔圆盘上特化丛多项式的对数凹性

Wonwoo Kang、Kyeongjun Lee、Eunsung Lim，[Unimodality and Cluster Algebras from Surfaces](https://arxiv.org/abs/2508.04396v4)，第 25 页猜想 1。对无穿孔圆盘和一条层状曲线，询问每条弧的专门化系数序列是否对数凹。这里须逐字核对曲面范围，其他曲面上的例子不能直接回答这一版。

Scott Schubr 的 [Simple negative zeros of cluster polynomials for a single lamination in a disk](https://research.luminaryoddities.org/LO-2026-0316/v/1) 报告了同范围内更强的零点结论。已有公开解答主张，故排除。没有复核其证明细节。

### 4　树的标号能否恰好达到指定总和

选定 Meiping Xu，[Bounds for Maximum Edge-Sums of Trees Under Vertex Labelings and Graceful Labelings](https://www.mdpi.com/2227-7390/14/23/4367)，Mathematics 14(23) (2026)，4367，2026-11-27 发表。[DOI](https://doi.org/10.3390/math14234367) · [第 7 节](https://www.mdpi.com/2227-7390/14/23/4367#sec7-mathematics-14-04367)。查阅出版社 PDF 第 14 页的 **Open Problem (Sum-existence intermediate proposition)**。论文使用简单无向树，顶点数为 \(n\)。对一个双射 \(\sigma:V(T)\to\{1,\ldots,n\}\)，记 \(S(\sigma)=\sum_{uv\in E(T)}|\sigma(u)-\sigma(v)|\)。问题是每棵树是否都有一个使 \(S(\sigma)=n(n-1)/2\) 的双射。题中没有最大化、边长互异或限于大 \(n\) 的条件。

取此题的理由是可以利用二分图的结构把目标等式分离成两个带权排列和，失败的同余类又能指导局部交换。用二分部内排列来计算极值，与证明指定整数一定可取，具有不同的证明义务。数值探索在七个顶点时即发现单纯分块做法的反例，见 `research.md` 和报告第 10 节。

## 易混淆的既有结果

- Ramon Ferrer-i-Cancho、Carlos Gómez-Rodríguez 与 Juan Luis Esteban，[The variation of the sum of edge lengths in linear arrangements of trees](https://arxiv.org/pdf/2006.14069v2)，附录 C 定理 6，[期刊版](https://doi.org/10.1088/1742-5468/abd4d7)。任意树的最大值至少为星树的最大值。有限个整数的最大值达到或超过某数，仍然允许这个数本身缺失。Xu 关于 \(S(T)\) 等号刻画的结论也用最大值。
- Meiping Xu，[Tight Bounds and Extremal Structures for the Maximum Linear Arrangement of Unicyclic Graphs](https://arxiv.org/abs/2612.36537)。研究单圈图的最大线性排列，图族和量词均有区别。
- David J. Grynkiewicz、Andreas Philipp 与 Vadim Ponomarenko，[Arithmetic-progression-weighted subsequence sums](https://arxiv.org/abs/1102.5351v2)，[期刊版](https://doi.org/10.1007/s11856-012-0119-8)，定理 1.1 的第二项。若一列元素没有全部落入有限阿贝尔群任何真子群的单个陪集，且长度至少为群阶加一，则用连续整数作互异权的排列和能覆盖该群。本题将群取为循环群，先平移、再除公因子便可得报告第 3、4 节相应结论。我们自证所需特例并形式化。该工具本身已有文献，亦不能直接解决平移界、分块递归和跨越叶子的问题。
- [On the gracesize of trees](https://arxiv.org/abs/2511.11331) 研究渐近可得到的不同边差数目。[Jonathan Dumas 的 AI 研究稿](https://aixiv.online/abs/2612.03218) 讨论几乎所有树的优美标号。[Bowen Liu 的加叶阈值工作](https://arxiv.org/abs/2612.24069) 处理给定树添加叶子后得到的树。[Ali Uyar 的 Lean 项目说明](https://aliuyar.dev/math/graceful-five-leaf-trees/) 涉及至多五片叶子的树。即便接受这些工作的结论，仍不能从其中任一项直接推出原题的全称结论。
- 对更强的优美树猜想还检查了 [TheoremDB](https://www.theoremdb.org/statements/graceful-tree-conjecture/) 和 [MathDB](https://mathdb.com/p/md7fa11d118f/graceful-tree-conjecture)。若其全称结论成立，把顶点标号整体平移 1 即可推出本题。我们只构造边差和，允许同一个边差出现多次。
- 枚举的无根树数可与 [OEIS A000055](https://oeis.org/A000055) 比较。实验代码用有根树递推重算，未将序列的表值写入断言。

## 查重做法和限度

以原文、作者和 DOI 为起点，先查论文站点与更新版，再查全文、公开 AI 解题档案和形式化平台。除精确题名，还用了下列组合。

- `"Sum-existence intermediate proposition"`、`"10.3390/math14234367"`、`"Bounds for Maximum Edge-Sums"`、`"Meiping Xu" tree`。
- `"graceful threshold" tree labeling`、`"sum of edge lengths" "every tree" exactly "linear arrangement"`、`attainable linear arrangement`、`edge difference sum`、`n(n-1)/2` 与 `tree labelling` 等变体。
- 英文和中文的优美树猜想、近似优美标号、所有树与几乎所有树的区别。结合 `Lean`、`formalization`、`AI`、`GitHub`、`TrureTuring`、`aiXiv`、`Hexagon`、`Luminary` 检索。对首项排除以公开短证为准，第二项以作者版本说明为准，第三项以同范围的可读主张为准。
- GitHub 只读代码及议题检索还使用 DOI 尾号、题名主要词组和问题英文短语。对选定题目没有找到能在原命题范围内复用的完整公开证明或仓库。搜索引擎的覆盖、更新延迟、私人资料、尚未索引及其他语言的结果均限制这句话的效力。没有把检索结果当作优先权证明，也没有把第三方解题声明当作已验证的依赖。

## 版本指纹

以下为本次核对时取得的 PDF 文件的 SHA-256。外部论文未随源码转载。出版社可能重排或更新文件，下载时请同时核对版号、题名和页码。

```text
bce78d332d14976a791494d748ac261ae85de842dd08110addfa32d4d3465db0  Xu, Mathematics 14(23), 4367
b3ddcaf49809db20872cfc68db6886d7b5766d82e698bb021f1b35ee29bfb2de  arXiv:2006.14069v2
a37f6d1d08acf502d9ba1afbb613d1bec702794d051bfab3516905fbbf57f823  arXiv:1102.5351v2
42df2c3c74b1cbdead9aae7642b9f3022ac5e4fc9cfe1d1c9f368fd8ce6fefb0  arXiv:2606.28198v1
fe7ba985774e76bd82fcaab6c0c92c64264dc362f24fa797820678a3f4b37e89  arXiv:2504.05123v5
067553952221dad1a7ae4e98b1ceb11e2370acf4d80dc71ba441ff9d76cc0457  arXiv:2508.04396v4
```
