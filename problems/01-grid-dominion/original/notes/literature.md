# 题源、选题与查重记录

核查日为 2026 年 12 月 27 日。筛选的四个候选、出处及舍弃理由见 [研究日志](log.md)。只深入研究下面第一篇论文中的同一个三部分猜想。本文未对外提交或联系作者，未付费访问资料。

## 原题与相关工作

- Jianning Su、Julian Allagan、Shanzhen Gao、Olumide Malomo、Weizheng Gao、Ephrem Eyob，[Dominion on Grids](https://www.mdpi.com/2227-7390/12/21/3408#sec3-mathematics-12-03408)，*Mathematics* 12(21), 3408，2024 年 10 月 31 日，[DOI](https://doi.org/10.3390/math12213408)。已逐项核对 §3 猜想 1(a)–(c) 的长度、k 的下界及 5×6 例外。原文给出 m≤9、n≤20 的有限数据。本文直接采用普通网格上最小基数支配集的定义，未采用该文代码中预置的支配数函数。
- [OEIS A350820](https://oeis.org/A350820) 的小网格计数用于独立比对。Stephan Mertens，[Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph](https://arxiv.org/abs/2408.08053)，2024。其固定图支配多项式的最低非零项同时给出最小基数及相应计数。已查其正文及表 5，未见这三个无限族的全称结论。
- [Q. F. Stout 的网格支配问题页](https://web.eecs.umich.edu/~qstout/constantques.html) 列出与 Livingston 关于定宽条带和最小权游走的早期工作。逐列转移、最短路与最小加法的周期技术均有先例。这里不主张这些一般方法为新创。
- [Allagan 与 Bobga](https://arxiv.org/abs/2512.24115) 的工作涉及若干其他图类。[棱柱图](https://arxiv.org/abs/2601.03488) 涉及环与两点路径的积，另有[树的计数](https://arxiv.org/abs/2601.03485)和[折扣命中支配](https://arxiv.org/abs/2609.31535)。按各自题名、摘要、可读原文区分了题目。

## 重点查重，最近的 AI 辅助工作

Timur Bakhodirkhodzhaev，[Optimal Domination in Periodically Perforated Graphs](https://doi.org/10.5281/zenodo.25152206)，2026 年 12 月 13 日版本。[DataCite 元数据](https://api.datacite.org/dois/10.5281/zenodo.25116635) 说明使用了 GPT-6.2 辅助。Zenodo 网页未能直接读取，随后通过作者链接取得 [LaTeX 全文](https://github.com/TimurAutomation/optimal-periodic-domination/blob/main/Article.en.tex)，另查了同仓库的 [Markdown 版本](https://github.com/TimurAutomation/optimal-periodic-domination/blob/main/Article.en.md)。

该文证明一类最优游走语言的有效正则性，给出有理生成函数与增长分类的一般框架，采用完整向量递推来认证算例。其具体模型在每个保留的三乘三小块中移去中心。查看了几何定义、一般定理、推论、周期情形和复现范围，未见 Su 等人普通网格的三条具体公式。一般理论可以为本题设计求解算法，不能仅凭它断言本题的精确常数。这里对整表递推和向量关系的使用与该文有联系，尤其是附加的全长度计算。

## 检索范围与局限

- 检索词包括 “Dominion on Grids” 与 “Conjecture 1”、 “minimum dominating sets” 与 “grid graphs” 及 “fixed width”、 “counting minimum dominating sets” 与 “rectangular grids”、 “dominions” 与 5k+1、7k+1、3k+1、原作者姓名与标题、中文关键词“网格图 最小支配集 个数”等，以及题名和 AI、Lean、proof 的组合。
- 查询公开网页、arXiv 题名摘要和全文检索、Crossref、DataCite、[OpenAlex 引用接口](https://api.openalex.org/works?filter=cites:W4403944469)、[Semantic Scholar](https://www.semanticscholar.org/)、[OpenCitations](https://opencitations.net/)。不同索引的引文数与版本合并规则有差异。按原文 DOI 对应的 OpenAlex 编号返回 9 项，部分为同一工作的预印本和期刊版。OpenAlex 补充题名查询受限，不能排除索引遗漏或未署引文的解答。
- 引用中有四个与 Python 和生成式 AI 教学相关的 Springer 章节。读到其中[第一篇](https://link.springer.com/chapter/10.1007/978-3-032-12313-8_32)、[第二篇](https://link.springer.com/chapter/10.1007/978-3-031-94943-2_13)、[第三篇](https://link.springer.com/chapter/10.1007/978-3-032-13056-3_24)的公开摘要，未能核对[另一篇](https://doi.org/10.1007/978-3-032-28475-4_12)的正文。未依据摘要推断全文必无相关内容。
- 在 [AI Proof Watch 图支配专题](https://aiproofwatch.com/problems/subtopic-graph-domination)、[OpenAI 公开数学清单](https://github.com/openai/math/blob/main/overview.tex)、[AFTD](https://rainwangphy.github.io/aftd-platform/blog/)、aiXiv、Hexagon 等查找已公布解答。对 “dominion” 的部分命中属于博弈论，需要排除同名异义。

**结论范围。** 原论文确实明确提出三项猜想，本次公开检索未发现同题的完整已公布解答。该结论有检索范围和时间限制，无法保证优先权。本文提供可复查的独立证明，尚未经过同行评审。
