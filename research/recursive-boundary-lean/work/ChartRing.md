# 原始射影坐标中的正规性障碍

本页记录样本邻域阶段。[全正矩阵证明](Universal.md)现已对每个正的 $10\times8$ 矩阵建立同一对障碍。

## 声明

[Normal.in_every_open](../output/projection/audit/Normal.txt#L434-L448)对每个非空实 Zariski 开集给出一个有序最大子式全正的 $10\times8$ 矩阵。对这个矩阵，[同一条四步链](Witness.md)同时违反以下条件。

* A.1 的固定维数实图册。这条路线不要求任何正规性。
* A.2 的通常正规性约定。即使只检验每一层的[标准仿射图坐标环](../output/projection/Projection/Coordinate.lean)为整闭整环并向后代传播，省略图册和 P2，这个检验仍失败。
* 本单元[带定向和 P2 的坐标定义](Canonical.md)的两种正规性读法。删除正规性时仍用整块实部上的 A.1 赋值。

[open_family](../output/projection/audit/Normal.txt#L421-L433) 还给出整数样本的一个共同欧氏开邻域。上述矩阵可从这个正开族中选取。每个矩阵都有第四复分量 $Y$，其实部含一个**非空八维相对开片**，开片上每个点都属于第四子区内点，每个点都在某个标准 Plücker 仿射图内。在该图上，复坐标环是整环但不整闭，而且它在这个实点对应极大理想处的局部化仍不整闭。[BadPoint 和 BadPatch 的实际定义](../output/projection/audit/Normal.txt#L75-L106)量化的图允许随点变化。相对开性针对 $Y(\mathbb R)$，没有选取正规化后的分支或光滑部。

[no_normal_family](../output/projection/audit/Normal.txt#L449-L462)是单独的全尺寸否定。它只针对保留通常正规性假设的读法。A.2 明确讨论过某些非正规例子，不能把这个附加要求强行用于它们。A.1 的独立否证入口是 [AllSizes](../output/projection/Projection/AllSizes.lean)。

## 如何从局部方程得到原始坐标环

1. [Pencil](../output/projection/Projection/Normal/Pencil.lean) 把[负平方证书](Normal.md)的分母消去过程保留为实多项式 $A,d,D$。在四壁图的整个实部有 $A^2=Dd^2$，其中 $d$ 在实部不恒为零，所选中央实点处 $D<0$。不要求 $d$ 在该点非零。等式在稠密构造片的分母非零处得到，再乘上分母的保护因子，利用素理想消去。复仿射簇的理想由真实构造片生成。
2. [Graph](../output/projection/Projection/Normal/Graph.lean) 取实图坐标 $y$，以原始基变换 $B$ 形成整组 Plücker 坐标 $\Phi(y)=\Delta(\operatorname{graph}(y)B)$。每个分量是实多项式。逆向 Cauchy–Binet 展开给出实线性形式，分别恢复常量 $1$ 和每个 $y_j$。因此存在任意充分大次数的齐次提升。该实像上消失的复齐次方程，先限制回图，再由稠密性及不可约性推出在整个复射影分量上消失。
3. [Transport](../output/projection/Projection/Normal/Transport.lean) 把 $A,d,D$ 分别提升到 $2N,N,2N$ 次。选取在指定点非零的原始坐标 $i$。在截面 $v_i=1$，平方关系两端同乘 $\Phi_i^{-4N}$。判别式系数变成 $\Phi_i^{-2N}D$，仍为负数。由素性可以同时避开 $d=0$ 和 $\Phi_i=0$，故分母在这个图上不恒为零。
4. [Chart](../output/projection/Projection/Normal/Chart.lean) 将任意复图多项式齐次化，再乘一次 $X_i$。它在图外自动消失，在图内与原多项式有相同的零点。这证明标准图的复消失理想等于由归一化实代表给出的理想。不可约性给出非空图上该理想为素理想。
5. [Square](../output/projection/Projection/Normal/Square.lean) 和 [Point](../output/projection/Projection/Normal/Point.lean) 分别用于标准图的复坐标环与点处的局部环。在任一整闭读法下，分式 $A/d$ 属于相应环，且平方为 $D$。它由实多项式给出，共轭固定，故在实点的值为实数，与负平方矛盾。点坐标使用真正的原始射影比值，局部环为该标准图坐标环在求值核的局部化。
6. [Patch](../output/projection/Projection/Normal/Patch.lean) 将中央点附近的严格负判别式与第四层整个实簇等于中央片的局部等式合并。保留上述所有性质的邻域与中央片相交，投到八个下行坐标即为非空欧氏开集。经开图和射影嵌入运回，得到整块开片上每点的结论。[Failure](../output/projection/Projection/Normal/Failure.lean) 将它放到真实四层射影赋值中，得到两条独立障碍和开集量词。

## 复用

本批复用原有的 [OpenAI 齐次化](../output/lean/Boundary/Homogenize.lean)、[Cauchy–Binet 作用](../output/lean/Boundary/MinorAction.lean)、[Tau Ceti 标准仿射图](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Projectivization/AffineChart.lean#L67-L92)、[Mathlib 整闭性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean)和[素理想局部化](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Localization/AtPrime/Basic.lean)。本地初版[局部环证书](../output/lean/Boundary/RationalSquare.lean)已直接得到局部化失败，本批为换图保留了消元后的三项多项式。没有引入新的外部依赖。查阅的[Resolution 工程概览](https://www.math.ias.edu/~bhatt/resolutions/overview-2026-12-07.pdf#page=65)在相关仿射图定义中已要求整闭性，不能直接用来证明本例的失败。许可和依赖锁定见[记录](../output/lean/DEPENDENCY.md)。

**English.** The failure of normality holds on a nonempty relatively open eight-dimensional subset of the entire real locus of the fourth component. Every point of this patch lies in the assigned real interior. In a standard Plücker chart containing that point, both the complex affine coordinate domain and its localization at the evaluation ideal fail to be integrally closed. A pencil gives a polynomial identity $A^2=Dd^2$ with $d$ nonzero in the coordinate domain and $D$ negative at the real point. Homogeneous lifts of degrees $2N,N,2N$ preserve the identity and the sign on returning to the original coordinates. Integral closedness would make $A/d$ regular there. Conjugation would force its value to be real. The normality obstruction uses the usual A.2 convention. The independent A.1 obstruction applies with either setting of that convention.
