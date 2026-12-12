# 任意尺寸的 Grassmannian 对应

[Assertion](../output/projection/Projection/Grass/Assertion.lean) 直接用 Mathlib 的 `Module.Grassmannian` 表达源与目标。取 $k\ge1,\ n\ge k+4$。目标为 $\operatorname{Gr}(k,k+4)$，在 Mathlib 中以商模的秩 $(k+4)-k=4$ 标记。源相应为商秩 $n-k$。负结论分别是[只检验图册及其传播](../output/projection/audit/Grass.txt#L328-L345)和[带定向与 P2 的本地候选](../output/projection/audit/Grass.txt#L346-L364)。二者保留原题全部尺寸、实 Zariski 开集、正矩阵量词。定义的数学范围见[候选对照](Canonical.md)。共享 Comparator 的状态没有改变。

## 线性坐标与点集

[Coordinates](../output/projection/Projection/Grass/Coordinates.lean) 直接对通用矩阵使用 [Tau Ceti 的子式置换定理](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/ExteriorPower/Plucker.lean#L111-L127)，再作多项式求值。一个非递增且无重复的标号所需的符号与标架无关。重复标号对应零。递增元组直接用对应列集的坐标，得到对任意域都成立的线性单射 `alternating` 及左逆。因而这里保留的冗余坐标与通常 Plücker 嵌入只差一个线性嵌入。

[Space](../output/projection/Projection/Grass/Space.lean) 直接复用上游的 [Plücker 映射和单射性](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Grassmannian/Plucker.lean#L39-L89)、[商拓扑与 Mathlib 对应](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Grassmannian/Basic.lean#L209-L252)。它给出复 Grassmannian 的点集等价、通常实或复拓扑的闭嵌入，以及标架表示式。射影复闭包和复维数独立采用齐次 Zariski 拓扑。

[Equation](../output/projection/Projection/Grass/Equation.lean) 将固定四行的重构公式推广到所有正秩。写 $R_I(x)_{aj}=x_{I[a\leftarrow j]}$，对全部标号 $I,J$ 取
$$
\det(R_I(x)_J)=x_I^{\,k-1}x_J.
$$
对标架的子式向量 $x$，重构矩阵等于枢轴块的伴随矩阵左乘原标架。反向取一个 $x_I\ne0$，公式直接给出代表标架。这是有限个整系数 $k$ 次齐次方程的[点集刻画](../output/projection/audit/Grass.txt#L199-L221)，未声称生成概形理想。复化实向量后齐次消失等价，故**全部**射影实点与实子空间 Grassmannian 对应，且在通常拓扑下同胚。

## 映射和值域

[Source](../output/projection/Projection/Grass/Source.lean) 证明全体非负源子空间在满标架商拓扑中闭。任意代表的有序最大子式全非负或全非正，后者可把第一行乘以 $-1$。这是存在非负代表的条件，适用于 $k=1$，没有低阶子式假设。由[正交标架紧性](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Grassmannian/Orthonormal.lean#L354-L376)，源部分紧。

[Image](../output/projection/Projection/Grass/Image.lean) 以子空间 $W$ 在行向量映射 $v\mapsto vZ$ 下的线性像定义映射。正矩阵的[保秩定理](Product.md)对所有源成立，故不需排除特殊代表或核方向。以开商映射限制到非负部分，在满标架上由矩阵乘法连续性推出整个映射连续。其像紧而闭，且由[有限齐次符号](../output/projection/Projection/TreeSigns.lean)描述。最后换回 Mathlib 的子模对象。[底层子模等式与精确值域](../output/projection/audit/Grass.txt#L311-L327)对任意代表成立。这些接口没有假定图册或递归结论。

## 恢复

沿用原 [Tau Ceti 锁定源与逐模块摘要](../output/projection/audit/Upstream.tsv) 及 [Apache-2.0 许可](../output/lean/license/TauCeti-LICENSE)。本批无新增上游依赖。[60 项核验](../output/projection/audit/Grass.txt)包含所用五个上游定理的前提与公理。早期的固定尺寸工程保持独立，便于在没有上游扩展的机器上检查其必要条件。

**English.** The complex target, the real target and the nonnegative source are identified with Mathlib Grassmannians indexed by quotient rank. Tau Ceti's fixed-rank Plücker map is followed by a split linear injection into all alternating labels. The inverse on the image restricts to sorted tuples. Integer homogeneous equations of degree $k$ identify the point set, including its entire real locus. For a positive external matrix the submodule projection is defined on the whole nonnegative Grassmannian and is continuous. Its full image is compact, closed and semialgebraic. The final negative statements use these exact ranges, with the full generic-open quantifiers.
