# 从非负源平面到目标平面

[原题](../input/06-tree-amplituhedron-positive-geometry.md)对任意非负 $k$ 平面取乘积像。若乘积会降秩，先取属于目标 Grassmannian 的行空间将可能丢点。以下一般秩定理独立消除这个疑问。设 $k\le m\le n$，$C$ 为满秩 $k\times n$ 矩阵，有序最大子式非负。$Z$ 为 $n\times m$ 矩阵，有序最大子式严格正。

1. [ExtendFrame](../output/lean/Boundary/ExtendFrame.lean) 的 `first_omission` 在 $k<n$ 时选择最小的列标 $d$，使得存在不含 $d$ 的正最大子式。所有更早的列都出现在每一个正最大子式中。给 $C$ 最上方加一行，只在第 $d$ 列取 $(-1)^d$，下标从零起算。对包含 $d$ 的列集沿首行展开。若余子式非零，列集中的 $d$ 必在第 $d$ 位，故两个符号相消。选一个原来不含 $d$ 的正子式，再把 $d$ 插回去，就得一个严格正的新子式。
2. [ProductRank](../output/lean/Boundary/ProductRank.lean) 逐次扩充至 $m$ 行。扩充后的方阵乘积行列式由 Cauchy–Binet 公式给出。所有项非负，至少一项严格正。对应线性映射满射。逐次删去新增的首行仍然满射。因而 $\operatorname{rank}(CZ)=k$，包括所有非负源边界点。
3. [TreeMap](../output/lean/Boundary/TreeMap.lean) 在子模上直接用 `Submodule.map`。源域中的点是具有一个非负标架的 $k$ 维子模。线性像的维数恒为 $k$，且与任意代表标架先乘 $Z$ 再取行空间相同。[TotalImage](../output/lean/Boundary/TotalImage.lean) 在固定尺寸上给出 `tree Z = Set.range (treeMap hp)` 和用此值域表述的否证。`hp` 提供的是 $Z$ 的有序最大子式严格正。

[原始审计](../output/lean/audit/TotalImage.txt)第 117–138 行展示实际映射与原始量词。复用了 [OpenAI 的有限 Cauchy–Binet](../output/lean/Boundary/CauchyBinet.lean) 以及 Mathlib 的首行展开、`Fin.succAbove` 和 `Finset.orderEmbOfFin_unique`。另核对 [GDM TotalPositivity](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/TotalPositivity/Basic.lean) 的乘积定理，其前提按阶要求子式符号。这里仅有**最大**子式的条件，未直接采用这些乘积定理。未在本次检索到的 Anthropic 与 OpenAI 上游中找到具有同一前提的独立保秩结果。

**English.** Every nonnegative $k$-plane maps to a $k$-plane for a positive $n$ by $m$ matrix with $k\le m\le n$. Choose the first column that can be omitted by a positive minor. Every earlier column belongs to every positive minor. A new top row supported at this column therefore has a fixed cofactor sign, which can be corrected once. Extend the source frame to $m$ rows and apply Cauchy–Binet to the resulting square product. Dropping the extra output coordinates preserves surjectivity. Thus the region in the Lean statement is precisely the image of the entire nonnegative Grassmannian, with no dropped source points.
