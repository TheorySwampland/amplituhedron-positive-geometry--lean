# 整个初始内点的光滑定向

[every_oriented](../output/projection/audit/Orientation.txt#L434-L445) 在任意 $k\ge1$、$n\ge k+4$ 的全部正矩阵上成立。实区域取 [Mathlib 子空间映射的完整值域](Grassmannian.md)，复母簇取相同坐标中的复 Grassmannian。初始对满足包含正规性的基础几何要求，整个相对内点存在光滑定向。[tree_oriented](../output/projection/audit/Orientation.txt#L426-L433) 指出可以选取一张覆盖内点的正向图及其反向。

结合已经完成的递归否证，[fails_for_all_orientations](../output/projection/audit/Orientation.txt#L446-L465) 在每个非空实 Zariski 开集中给出一个 $10\times8$ 正矩阵。它有这样的初始定向，但对每一种正规性读法、每一个初始定向、每一个有理形式类，所需的递归公理都不能全部成立。这里没有声称排除单独满足某些顶层极点条件的有理式，也没有假设所有实 Grassmannian 都可定向。

## 为什么能用一张图

设 $Z$ 有 $m+1$ 列，全部有序最大子式正，$m+1\le n$。以下行标从零开始。令
$$
r(t)=\sum_{i=0}^{n-1}(-t)^i Z_i.
$$
取任一递增 $m$ 元组 $s$。把 $r(t)$ 放在 $Z_s$ 的上方，所得行列式关于 $t$ 的首项系数严格正。若 $d$ 是 $s$ 漏掉的最小行标，则先前各项有重复行，$d$ 项要把首行向下移 $d$ 次才得到递增次序，恰抵消系数 $(-1)^d$ 的符号。[Leading](../output/projection/Projection/Orient/Leading.lean) 选取同时适用于有限多个 $s$ 的小正 $t$。

固定一个 $s_0$，令 $A$ 为首行取 $r(t)$、其余行取 $Z_{s_0}$ 的正行列式方阵。右乘 $A^{-1}$，首行成为第一标准行。沿它展开行列式证明 $ZA^{-1}$ 删去第一列后仍有正的有序最大子式。[Projection](../output/projection/Projection/Orient/Projection.lean) 在每一步把较小的基变换补为分块方阵，得到对任意 $k\le m\le n$ 的[降秩命题](../output/projection/audit/Orientation.txt#L186-L206)。对本题迭代四次，有可逆矩阵 $B$ 和 $k$ 个枢轴位置 $I$ 使 $(ZB)_I$ 成为正的 $n\times k$ 矩阵。由 Cauchy–Binet，
$$
\det (CZB)_I>0
$$
对每个非负满秩源标架 $C$ 成立。因此原始实像的每个点都在换基后的同一 Grassmannian 图中。选择 $B,I$ 只依赖外部矩阵，未要求这些选择随外部矩阵连续。

## 定向和浸入

* [Action](../output/projection/Projection/Orient/Action.lean) 以 Cauchy–Binet 把每个换基后的最大子式写成原始所有标号上的实线性齐次式。将归一化标架 $[I_k\mid Y]$ 按枢轴顺序排好，再右乘 $B^{-1}$ 得到返回原始坐标的参数化。逆向坐标为换基后单列替换子式与枢轴子式的比值。
* [Open](../output/projection/Projection/Orient/Open.lean) 证明上述参数化为到全体实 Grassmannian 的开嵌入。它的逆限制到实内点，再重排 $4k$ 个坐标，给出全内点到 $\mathbb R^{4k}$ 的开嵌入。
* [Immersion](../output/projection/Projection/Orient/Immersion.lean) 在任一非零原始子式处归一化。返回原始坐标的映射在该点附近解析，逆向的上述比值同样解析，链式法则给出左逆微分。因此原始射影空间中的参数化确为浸入。
* [Existence](../output/projection/Projection/Orient/Existence.lean) 用此图作为每一点的首选图，过渡映射为恒等，得到光滑流形、模型的标准方向、全图册方向相容性与可反转的方向选择。初始方向存在无需在不同连通分支之间另设相容假设。

## 上游

采用已有的 [OpenAI Cauchy–Binet 节选](../output/lean/Boundary/CauchyBinet.lean)、[Mathlib 按行展开](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L790-L810)、[多项式解析性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Analytic/Polynomial.lean#L60-L92)和 [Tau Ceti 对正向图册的定向提升](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/Manifold/Orientation/Lift.lean#L500-L512)。查重的全非负矩阵工作要求全阶子式条件，不能直接提供这里对矩形正最大子式的共同枢轴。在本次查询的三家源码索引、Tau Ceti 和正 Grassmannian 相关线上条目中未定位到直接可用的共同枢轴定理。未新增外部依赖。

**English.** Every positive input admits a single target Grassmannian chart containing the entire image. To reduce the rank by one, insert the common row $\sum_i(-t)^i Z_i$ before every increasing tuple of the remaining size. The first omitted row gives a positive leading coefficient. A common sufficiently small positive parameter works for all tuples. Normalize one such square block and remove its first column. Four iterations and Cauchy–Binet give a common nonzero pivot on every nonnegative source plane. The corresponding coordinates embed the full real interior as an open subset of $\mathbb R^{4k}$. The original projective parametrization is an immersion by a local analytic left inverse. Thus a smooth orientation exists initially even on the counterexamples, for which every orientation and every form fail the full recursion.
