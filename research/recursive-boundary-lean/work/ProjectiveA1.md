# 全尺寸射影递归检验

[实际类型和公理](../output/projection/audit/AllSizes.txt#L426-L455)中的 `Boundary.Projective.no_projective_recursion` 排除下式。这里的 $P$ 明确定义成未定向的区域必要条件及在每个余维一分量上继续检查的要求。
$$
\forall k,n\in\mathbb N,\quad 1\le k,\quad k+4\le n
\ \Longrightarrow\
\exists\,\varnothing\ne U\ {\rm Zariski\ open},\
\forall Z\in U,\quad Z>0\ \Longrightarrow\
P_{4k}(\mathrm{Gr}_{\mathbb C}(k,k+4),\mathcal A_{n,k,4}(Z)).
$$
$Z>0$ 精确指每个递增的 $k+4$ 行标号在原列顺序下的行列式为正。开集位于原始实矩阵空间。任意满足边界条件和 P1 的正几何，遗忘定向及有理形式之后都必须通过这个检验。更少的字段也足够，`no_projective_atlases` 只检查整个相对内点集的图册及其递归，且直接对全部非负源子空间取映射值域。

## 载体

[ProjectiveA1](../output/lean/Boundary/ProjectiveA1.lean) 用 Mathlib 的 `Projectivization` 同时定义实、复射影点。实空间带非零向量的商拓扑，复空间在代数运算中用齐次多项式非零给出的主开集。实点是标量扩张所诱导映射的逆像。该映射是单射。子对取集中的内点和闭包直接使用整个实部的子空间拓扑。随后在复 Zariski 拓扑中对实边界取闭包，在其子空间上用 `irreducibleComponents` 和 `topologicalKrullDim`。核验文件中[单独按定义归约](../output/projection/audit/AllSizes.lean#L8-L36)检查了拓扑、零维和后继运算。

[ProjectiveTree](../output/lean/Boundary/ProjectiveTree.lean) 使用全部 $k$ 元组作标号。它们是标准 Plücker 坐标连同重复列的零和置换标号的有符号副本。复母簇为复满秩标架的射影像。实区域是存在非负满秩标架 $C$ 时 $CZ$ 的射影像。[image_nonzero](../output/projection/audit/AllSizes.txt#L251-L257) 在任意容许尺寸上证明全部源的像都有非零代表。`image_independent` 对有相同行空间的标架证明投影相同，`tree_range` 确认确是整个非负 Grassmannian 的值域。

## 证明

* [ProjectiveModel](../output/lean/Boundary/ProjectiveModel.lean) 在 $(4,10)$ 用全体齐次消失条件确定一条射影直线。先前已证枢轴恢复的四次方程恰好切出整个复 Grassmannian。对实际实边界的满秩代表集，齐次闭包给出的点集等于射影 Zariski 闭包。点模型到射影像的同胚将极大不可约集和全局 Krull 维数一起传递。
* [RealLine](../output/projection/Projection/RealLine.lean) 用全部子式把实行空间送到实射影点。实平面空间紧，实射影空间 Hausdorff，故连续单射给出闭嵌入。若一个复标架的射影点属于实射影空间，所有相对子式比值都实。在非零枢轴上归一化即得同一分量中的实标架。整个实部等于行空间模型的像。
* [Transport](../output/projection/Projection/Transport.lean) 给出实内点、相对闭包、实边界、复闭包和子区赋值的逐项等式。框架模型中的每个实际余维一分量均给出射影点模型的余维一分量。两个模型对同一实内点集容许图册的要求等价。
* [AllSizes](../output/projection/Projection/AllSizes.lean) 对图册递归作四次特殊化。由 [Minimal](../output/projection/Projection/Minimal.lean) 中的开族反例，任何给定的非空实 Zariski 开集都含违反图册要求的正矩阵。用 $(4,10)$ 排除全称量词，无须假设其他尺寸成功或失败。

## Scope

The two final theorems quantify over all positive integers $k$, all $n\ge k+4$, a nonempty real Zariski-open set for each pair, and all positive external matrices in that set. The real and complex spaces are actual projective spaces with distinct topologies. Only the real-manifold part of A.1 and the obligation to propagate it in P1 are needed. The second theorem uses the range of the total map on the nonnegative Grassmannian and drops even the sign and density tests. Neither statement defines an orientation or a rational top form. They are independent of the normality convention and of any choice of residues. An official full-problem Comparator run is unavailable.
