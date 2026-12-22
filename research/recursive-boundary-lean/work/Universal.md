# 每个正矩阵都有同一对障碍

## 核验结果

[最终类型和传递公理](../output/projection/audit/Universal.txt#L486-L513)中的 `Boundary.Universal.all_positive` 与 `all_fail` 只假定 $Z$ 是 $10\times8$ 实矩阵且每个严格递增的八行选择给出正行列式。没有固定样本邻域、额外一般性或预先成功的父层递归假设。

* 对每个这样的 $Z$，[Flag](../output/projection/Projection/Witness.lean) 都是从原始 Grassmannian 与全部非负源的实像起步，连续四次用上一层实际边界的复 Zariski 闭包及 A.1 实赋值得到。复维数依次为 $16,15,14,13,12$。每层的区域真包含在上一实区内，且生成相应复分量。
* 同一第四实内点含八维和十二维相对开片。无论选哪个固定自然数，都不存在覆盖整个第四内点的该维图册。每个第四实区点都有非负源平面，属于第三层的真实边界，可从第三内点和第三实部中的区域外侧分别逼近。
* 八维开片在第四复分量的整个实部相对开。片内每点都在第四实内点中，其复仿射图局部环不整闭，所在标准图环也不整闭。这给出 A.2 通常正规性下的独立否证。
* 只用 A.1 的维数要求和 P1 传递已足够。全正矩阵集合有非空欧氏内部，故任何备选的非空实 Zariski 开集都包含反例。原题只要求一般数据，见[原量词](../input/06-tree-amplituhedron-positive-geometry.md)。[先前的开族](Witness.md)已经足以排除该量词。这里进一步覆盖自足稿所述的每个正矩阵。
* 本结果不假定或断言前三个子区的整个内点是流形。若提前删去奇异实点、只取满维分支或替换为正规化，取集已变，不能直接套用。见[取集检验](TwelvePatch.md)。

## 原稿对应

[自足稿](../input/four-wall.tex)与缓存提交 [6e83ecd](https://github.com/TheorySwampland/research-atlas-cache/blob/6e83ecdb93e0e2034344cb4a3a36c9bb72096a47/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/output/four-wall.tex)一致，后续[纸面复核](https://github.com/TheorySwampland/research-atlas-cache/blob/9004dfc00d6c69adc15428390cb2fd32b378321c/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/review.md)未改该稿。历史 [10884f6 尝试](../input/attempt/proof.md)和[实内点稿](../input/attempt/work/real-interior.md)的关键步骤见[既有映射](Correspondence.md)。本批在 §5 采用另一套显式坐标，两侧都用已有有理逆截面。下表标出差异。

| 自足稿 | Lean 对应 |
| --- | --- |
| §2 四道墙、逐级选择 | [实际递归](Flag.md)选择全局不可约分量，逐级赋值。这里沿用 [traced_flag](../output/projection/Projection/Flag.lean)，由同一图跟踪第三、四分量。 |
| §3 第四面的识别 | [Trace](../output/projection/Projection/Universal/Trace.lean) 的 `central_family` 从闭墙像的一个开片延拓至整个中心图。反向局部包含由生成集上的秩方程和无实横截线给出。 |
| §3.1 复正规性 | [Failure](../output/projection/Projection/Universal/Failure.lean) 的 `bad_patch` 在原始 Plücker 坐标中用[分式平方证书](ChartRing.md)逐点证明不整闭，绕过连通纤维论证。 |
| §3.2 与 §4 真实边界 | `boundary_patch` 用开启第四道墙的像、[标架极限](../output/lean/Boundary/ReachLimit.lean)及[第三实区的反射](../output/lean/Boundary/ActualTrace.lean)证明两侧逼近。`locus_patch` 在同一点附近给出第四整个实部、实内点和中心图三者的相等。 |
| §5 核、插值、Gram 行列式与秩 | 下述三斜率公式和两个连续逆截面分别实现闭墙开片与负判别式开片。[审计](../output/projection/audit/Universal.txt#L403-L475)含显式严格不等式。没有逐式形式化稿中的 Gram 矩阵求导。 |
| §5 最后一步 | [two_patches](../output/projection/Projection/Universal/Trace.lean) 先在仿射图中给出纯 A.1 结果，再将真实图传至射影点空间。维数不相容来自 [GDM 的 Borsuk–Ulam 路线](Dimension.md)。 |

## 三斜率证书

取前八行为基，商去前两轴。把最后两行在余下六个坐标上的分量写作 $u,v$，令 $a=u+v$。下标从零开始。由[余子式关系](../output/projection/Projection/Universal/Sign.lean)，$u,v$ 在每对 $(2i,2i+1)$ 上的符号是 $(-,+)$，任意相邻两行组成的 $[a,v]$ 二阶行列式为正。令
$$
 b_i=\frac{v_{2i+1}-v_{2i}}{a_{2i+1}-a_{2i}},\qquad
 d_i=a_{2i} b_i-v_{2i}=a_{2i+1}b_i-v_{2i+1},\qquad
 \Delta_i=\det[a,v]_{\{2i,2i+1\}} .
$$
则 $d_i,\Delta_i>0$。$b_i$ 严格介于两个相邻比值 $v_j/a_j$ 之间。[Slope](../output/projection/Projection/Universal/Slope.lean) 证明 $1>x=b_0>y=b_1>z=b_2>0$。

将两行六列标架转置分成三个两行块，取 $c=(1,1,1+t)$ 与
$$
 H_i=[a,v]_{\{2i,2i+1\}} F_i,\qquad
 F_i=\begin{pmatrix}c_i+b_i(1-b_i)&-b_i\\ b_i-1&1\end{pmatrix}.
$$
[Block](../output/projection/Projection/Universal/Block.lean) 证明 $\det F_i=c_i$，$\det(F_i-F_j)=(b_i-b_j)^2$。[Weight](../output/projection/Projection/Universal/Weight.lean) 由前两对恢复共同第四权重 $(1,0)$。在 $t=0$，剩余的每对向量相同，均为 $d_i(1-b_i,-1)$，与第四权重按序组成正标架。

**正侧。** [Opening](../output/projection/Projection/Universal/Opening.lean) 算出第四开度是 $(a_5-a_4)t$。所有其余严格条件在零点成立，因而对充分小的 $t>0$ 保持。固定这样一个 $t$ 后，原有理逆截面在所得图点的邻域内恢复正参数，给出八个自由实坐标。令 $P,Q$ 是两个实际投影图矩阵，$G_0$ 是第四叶向第一块的投影。由[消元](../output/projection/Projection/Universal/Elimination.lean)和[三个行列式](../output/projection/Projection/Universal/Determinant.lean)，$L=(1+t)\det G_0>0$ 且
$$
 L(\det P,\det Q,\det(P-Q))
   =\Delta_1((x-z)^2,(y-z)^2,(1+t)(x-y)^2).
$$
于是[二元二次式的判别式](../output/projection/Projection/Universal/Pencil.lean)满足
$$
 L^2\operatorname{disc}(P,Q)=\Delta_1^2t(x-y)^2\bigl[t(x-y)^2-4(x-z)(y-z)\bigr].
$$
再令 $0<t<4(x-z)(y-z)/(x-y)^2$ 即严格为负。这个条件和可达性在同一个点同时成立，且均在邻域内保持。

**负侧。** 将第四叶比值写作 $1+s$。[Compatibility](../output/projection/Projection/Universal/Compatibility.lean) 给出的闭墙相容多项式为
$$
 -\Delta_0\Delta_1\Delta_2(x-y)
 \big[(x-z)(y-z)s^2+t(1+sx)(1+sy)\big].
$$
在 $t=0$ 时以 $s=0$ 为二重根且二次项为负。对充分小的 $t<0$，在 $s=0$ 处的值变正，二次项仍负。故有两个不同实根，连续选择其中一根，原比值保持为正。此时使用恢复后的闭墙参数得到开片。没有把负开度当作正源的允许动作。这张开片只用来把多项式恒等式延拓至整个中心图。

## 复用

本批没有引入新的外部依赖。先查本机三家和专业工程目录、现有 [上游记录](Source.md)、Mathlib 的互补子式与行列式接口。未找到对这组叶坐标的成套判别式和相容式。符号使用本单元 [minor_of_row_relation](../output/lean/Boundary/MinorCertificate.lean)，其所需的余子式展开和行更新来自 Mathlib。开像复用 [Reach](../output/lean/Boundary/Reach.lean) 与 [ClosedLeaf](../output/lean/Boundary/ClosedLeaf.lean)，延拓和局部化复用 [Extension](../output/lean/Boundary/Extension.lean) 与 [Normal](../output/projection/Projection/Normal/Point.lean)。上游投影、正源秩与维数输入沿用[前次审计](Verification.md)。

**English.** For every real $10\times 8$ matrix with positive ordered maximal minors, a single four-step flag of actual boundary components has fourth complex dimension twelve. Its assigned interior has open patches of dimensions eight and twelve. Every point of the eight-dimensional patch has a non-integrally-closed complex local ring. Every point of the fourth assigned set comes from a nonnegative source plane and is approached from both sides of the third boundary. The formulas above use three decreasing interpolated slopes. A small positive parameter simultaneously yields a strict negative pencil discriminant and an open image in the true boundary. A small negative parameter yields a different open image by solving the closed-wall compatibility equation for the fourth ratio. Polynomial continuation from the latter places the former in the same complex component. The real obstruction uses A.1 and P1 alone.
