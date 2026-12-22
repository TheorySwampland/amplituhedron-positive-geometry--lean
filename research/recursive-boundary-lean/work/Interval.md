# 射影区间的正向检验

参见 [ABL §2.4 的一维例子](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L455-L468)。本文检验本地[递归定义](Canonical.md)能否容纳一个完整的正维正例。取复射影直线的全部点作母簇，在实射影直线上取闭区间
$$
S=\{[x_0:x_1]\mid x_0x_1\ge 0\}.
$$
在 $t=x_1/x_0$ 坐标下，它是从零到无穷远的非负射影区间，取 $t$ 递增方向。原文有限区间 $[a,b]$ 经 $t=(x-a)/(b-x)$ 正好采用此坐标，故 $dt/t=dx/(x-a)-dx/(x-b)$。这个变量代换是书面说明，Lean 直接证明射影区间。

## 实区域和复分量

[Tau Ceti 的标准射影图](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Algebra/Projectivization.lean#L350-L392) 给出坐标 $t$ 和 $s=x_0/x_1$。在任何一张图中区域都是非负半轴，完整实内点为正半轴，边界恰为两个坐标点。[Segment](../output/projection/Projection/Line/Segment.lean) 还给出齐次等式与严格不等式的有限并。

[Zariski](../output/projection/Projection/Line/Zariski.lean) 对任一真闭集选外点和主开邻域，再选包含此外点的图。限制后得到一个不恒零的一元多项式，其根集覆盖图里的闭集。图外至多遗漏一点。因此所有真闭集有限，整条线不可约，非空不可约闭集的严格链长度最大为一。[Normal](../output/projection/Projection/Line/Normal.lean) 证明每张标准仿射图的坐标环同构于 $\mathbb C[t]$，故都为整闭整环。[Boundary](../output/projection/Projection/Line/Boundary.lean) 取两个实边界点的实际复闭包，按 `irreducibleComponents` 列全两个点，子区域分别恰为对应的单点。

## 方向和留数

[Orientation](../output/projection/Projection/Line/Orientation.lean) 用正半轴的全局参数给实内点定向。每个端点都存在一张朝内半轴图。对任何此类图，消失的局部坐标在非负侧取非负值，故导数非负。其微分为浸入，所以导数严格正。在第二端换回递增坐标时取倒数，导数变负。[Inward](../output/projection/Projection/Line/Inward.lean) 和 [Induced](../output/projection/Projection/Line/Induced.lean) 证明零端必须诱导正号，无穷远端必须诱导负号。相容图的全称量词已检验，也已排除两端根本没有图的情形。

[Dlog](../output/projection/Projection/Line/Dlog.lean) 取第一张图中的表达式 $dt/t$。第二张图中它为 $-ds/s$。设 $z$ 是任意相容的消失参数，$a(z)$ 是相应的 $t$ 或 $s$。已证 $a(0)=0$，$a'(0)\ne0$。令 $H(z)=a(z)/z$ 并以 $a'(0)$ 补零，直接复用 [Mathlib 的解析差商](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/DSlope.lean#L199-L205)。对数系数在该图中延拓为 $\pm a'(z)/H(z)$，中心值为 $\pm1$。[Residue](../output/projection/Projection/Line/Residue.lean) 和 [Rational](../output/projection/Projection/Line/Rational.lean) 同时验证分母有效域的稠密性、仅在这两点有极点和两个实际留数。见[首轮记录](../output/projection/audit/Line.txt#L206-L264)。

## 固定方向下的唯一性

[Prescription](../output/projection/Projection/Line/Prescription.lean) 先证明 $dt/t$ 通过 P1 与规定留数的测试。取任一竞争形式，令 $f(t)$ 和 $g(s)$ 是两图中的系数。它们未必在每个可去点都以原分式有定义。[Change](../output/projection/Projection/Line/Change.lean) 证明在重叠有效域上
$$
t f(t)=-s g(s),\qquad s=1/t.
$$
在每个有限点，由无其他极点和简单极点条件，$t f(t)$ 有局部解析延拓。由于表达式在任意局部图里稠密有效，延拓在交叠处一致。[Extension](../output/projection/Projection/Line/Extension.lean) 把它们接为整函数。无穷远端的留数为 $-1$，所以上式迫使该整函数在无穷远处趋于 $1$。由 [Mathlib 的 Liouville 定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/Liouville.lean#L136-L166)，整函数恒为 $1$。再由任意局部参数下的拉回公式，两个形式在共同稠密开集上相等，给出所需的形式商类唯一性。

[实际结论](../output/projection/audit/Interval.txt#L230-L255) 同时包含递增方向、反向及正几何存在性，对是否要求正规性均成立。[源文件](../output/projection/Projection/Line/Interval.lean)没有引用 #6 的否定定理。这个检验不解决奇异除子上所有表述之间的等价问题，也不影响独立的 A.1 否证。
