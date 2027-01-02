# 输入

[原题](06-tree-amplituhedron-positive-geometry.md)与 [ABL v2](https://arxiv.org/abs/1703.04541v2) 决定陈述和定义。手稿与复核记录提供候选论证，结论强度以逐项核验为准。

## 题面与定义

* **Atlas #6**　取 [chimingchang/theoretical-physics-research-atlas 的英文原件](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/06-tree-amplituhedron-positive-geometry.md)，提交 `a722fedb9ed234a86b93970e30ffcc32a6a0c9f5`。本地副本逐字节来自 `TopicRef/theoretical-physics--problem-atlas--chimingchang` 的该 Git 对象。与旧缓存相比新增了 $m=2$ 的文献进展，$m=4$ 的命题和量词一致。单个正矩阵上的失败尚不足以排除所求非空实 Zariski 开集。
* **ABL**　Nima Arkani-Hamed、Yuntao Bai、Thomas Lam，[*Positive Geometries and Canonical Forms*](https://arxiv.org/pdf/1703.04541v2)，2017-07-30 修订版。可从 [arXiv v2 作者源码](https://arxiv.org/src/1703.04541v2) 提取 `positive.tex`，也可读取[课题仓既有固定副本](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex)。该副本 SHA-256 为 `8314d592142d642baba564f75930b2414fddd4e192053fc6fc29a0670230e3be`。版本页所列为 [arXiv 非独占分发许可](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)，本单元仅记录精确出处和校验值。
* **Comparator**　取 [题面状态](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/problem/0006-tree-amplituhedron-positive-geometry/status.toml)与[说明](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/problem/0006-tree-amplituhedron-positive-geometry/statement.md)，提交 `e9f369ec3c7d63978e6af2a16a0481c44c794d27`。#6 标为 `Blocked`，尚无完整原题的 Lean 声明名或 Comparator 测试。此版锁定 [Lean 4.37.0-rc1](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/lean/lean-toolchain) 与 [mathlib 31ce06ea](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/lean/lake-manifest.json)。

| ABL v2 源码 | 对应要求 |
| --- | --- |
| [§2.1，406–417 行][p1] | P1 要求每个边界对继续满足正几何定义。P2 要求唯一非零有理顶次形式及规定的留数。 |
| [A.1，4496–4509 行][a1] | 在整个 $X(\mathbb R)$ 内取相对内点，其实流形维数须等于 $\dim_{\mathbb C} X$。由实际边界的复 Zariski 闭包选取余维一不可约分量 $C$，子区域是 $C(\mathbb R)\cap\partial S$ 在 $C(\mathbb R)$ 内取内点再取闭包的结果。 |
| [A.2–A.3，4527–4547 行][a2] | 通常假定复簇正规，在光滑部分处理有理形式，按右置对数微分取留数。文中也讨论放宽正规性的情形。改变后代空间或预先删去奇点会影响 A.1 的取集规则。 |

## 候选证明

[缓存提交 10884f6][attempt]的五份 Markdown 输入保留原有目录层级。另有两份独立的工作树快照，均用 [SHA-256 清单](SHA256SUMS)标识。

| 输入 | 用途 |
| --- | --- |
| [尝试入口](attempt/ATTEMPT.md)与[来源核对](attempt/source.md) | 记录尝试当时的结论、题面版本差异与前序研究。 |
| [proof.md](attempt/proof.md) | 四道墙的正交象限、实际递归分量、关联簇和复正规性障碍。 |
| [real-interior.md](attempt/work/real-interior.md) | 第三层边界的可达性、无实补全、八维开像与 A.1。用共同平移矩阵和插值排除实解。 |
| [divisor.md](attempt/work/divisor.md) | 继续降维到九维母面与八维除子，分析光滑性与留数约定。 |
| [four-wall.tex](four-wall.tex) | 同一尝试的 `output/four-wall.tex`，2026-12-12 03:13 UTC 取自工作树，已与[缓存提交 6e83ecd](https://github.com/TheorySwampland/research-atlas-cache/blob/6e83ecdb93e0e2034344cb4a3a36c9bb72096a47/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/output/four-wall.tex) 逐字节比对。第 5 节用外积配对的 Gram 行列式判定实补全，和上面的插值稿有别。 |
| [amplituhedron-update.md](amplituhedron-update.md) | research-task 的 [task/research-swarm/lean/review/amplituhedron-update.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/amplituhedron-update.md) 中的独立复核、具体坐标和 Lean 线索，2026-12-12 03:14 UTC 工作树快照。该复核稿所引自足稿哈希为 `ca3059c7…`，本目录自足稿为 `74eac361…`，两者版本有别。 |

## 恢复和使用范围

在本目录执行 `shasum -a 256 -c SHA256SUMS` 可校验八份输入。固定提交可由其 Git 对象恢复，工作树快照以本单元保存的原文件为准。输入中的链接已改为现行地址，其余内容与原件相同。独立阅读时可用上面的固定提交访问原题与缓存的相关资料。

上游查重还可读 research-task 的 [review/upstream.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/upstream.md) 和 [screen/upstream.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/screen/upstream.md)。本机公开源码索引为 `$TMPDIR/lean-feasibility-upstream.uPddSVc7Em/`，该临时路径只用于定位线索，正式工程需另行锁定实际依赖。

在所用 Atlas 版本中未见统一许可文件。原题仅作本次私有研究的输入。内部手稿和复核资料同样仅在授权范围内使用。各来源保留原有权利，工程依赖的许可另行记录。

[p1]: https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L406-L417
[a1]: https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L4496-L4509
[a2]: https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L4527-L4547
[attempt]: https://github.com/TheorySwampland/research-atlas-cache/tree/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection
