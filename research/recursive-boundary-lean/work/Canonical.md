# 带定向与规范形式的本地题面

## 可审的结论

[Answer](../output/projection/Projection/Answer.lean) 给出本单元对 [Atlas 原题](../input/06-tree-amplituhedron-positive-geometry.md)和 [ABL §2.1、附录 A](../input/README.md#题面与定义)的一份完整坐标化候选。使用同一份原始矩阵量词、同一个复 Grassmannian 和全部非负源的实像。定理 [no_canonical_family](../output/projection/audit/Answer.txt#L343-L358) 直接否定对每一尺寸选取非空实 Zariski 开集，且每一个合格的正矩阵都存在定向和相应规范形式的陈述。另一个[等值域表述](../output/projection/audit/Answer.txt#L359-L375)直接使用非负源子空间上的映射。

这是本地独立定义的 Lean 定理。共享 Comparator 仍缺少官方完整题面，未运行比对。下文的坐标约定和与文献的对应供 Owner 审阅。即使对 P2 的坐标表述持保留意见，[只需图册的否证](ProjectiveA1.md)也完全不依赖这八个后续模块。

## 逐条对应

| 位置 | 形式化和核验 |
| --- | --- |
| §2.1 复簇与实部 | [ProjectiveA1](../output/lean/Boundary/ProjectiveA1.lean) 取普通复、实射影点。有限实齐次方程、不可约性和 Krull 维数由 [Geometry](../output/projection/audit/Answer.txt#L85-L107) 检查。 |
| §2.1 实区域 | 非空、全实部中的子集、闭性、同一非零实代表上的有限齐次方程和严格不等式，以及 A.1 的内点闭包等式都列在定义中。半代数维数通过下述稠密的同维流形内点落实。 |
| A.1 实流形与定向 | [Oriented](../output/projection/Projection/Oriented.lean) 在整个相对内点的实际拓扑上要求 Mathlib 的光滑流形，并要求到实射影空间的包含在每个局部参数化中为光滑浸入。采用 Tau Ceti 的 [OrientationLift](../output/projection/audit/Form.txt#L1-L77)，方向相容性由图间过渡 Jacobian 的符号给出。 |
| A.1 边界与实赋值 | [Transport](../output/projection/Projection/Transport.lean) 对照实平面和射影点。先在实部取边界，再在复空间取 Zariski 闭包。选择全体维数降一的不可约分量，逐个在其整个实部按内点再闭包赋值。 |
| A.1 诱导定向 | [Collar](../output/projection/Projection/Collar.lean) 要求每个可用的半空间局部参数化都满足最后一个非负坐标朝内的符号规则。父区参数在正侧靠近边界时的符号必须与前 $d$ 个参数在子区诱导的符号一致。这条规则不排除没有这种图的点。 |
| A.2 正规性 | [Coordinate](../output/projection/Projection/Coordinate.lean) 逐个非空标准仿射图取复消失理想的商环。`normal = true` 时各层要求这些环为整闭整环。`false` 时删去这一要求，保留同一取集方式和一般点普通留数。 |
| A.2 有理形式 | [TopForm](../output/projection/Projection/TopForm.lean) 取仿射坐标微分外积的有限和，以公共多项式分母表示。形式的相等是按共同 Zariski 稠密开集上所有解析图中的相等取商。Jacobian 换参公式和等价关系已证。 |
| A.3 简单极点 | [Residue](../output/projection/Projection/Residue.lean) 在除子一个非空 Zariski 稠密开集上要求母子均有相容的解析坐标，且每个这种图中的对数系数限制都给出子形式。要求母簇光滑部分在这些除子以外处处全纯。 |
| §2.1 零维与 P1、P2 | [Geometry](../output/projection/Projection/Geometry.lean) 和 [Uniqueness](../output/projection/Projection/Uniqueness.lean) 对维数结构递归。所有子形式均需按诱导方向递归通过，父形式非零且对固定方向唯一。零维复簇为一点，实域为该点，形式为方向规定的 $\pm1$。 |

## 形式与留数如何读

写 $X\subset\mathbb P^{N}_{\mathbb C}$，在 $x_i\ne0$ 上取 $t_j=x_j/x_i$，保留常量 $t_i=1$。对维数 $d$ 的复簇，一份有理表达式为
$$
\omega=\sum_{I:\{1,\ldots,d\}\to\{0,\ldots,N\}}
  \frac{p_I(t)}{q(t)}\,dt_{I(1)}\wedge\cdots\wedge dt_{I(d)}.
$$
在局部解析参数 $u$ 下，取每组 $t_I$ 对 $u$ 的导数行列式，再按这些系数求和。分母可用的点必须含相对 Zariski 稠密开集，并在每个解析图中局部稠密。非零要求在某个可用光滑点的局部系数非零。表达式的等价关系比较共同稠密开集上的拉回系数，[商类型和等价关系](../output/projection/audit/Form.txt#L335-L408)使改变分母或参数标号本身不能破坏唯一性。

在 $Y\subset X$ 的一般光滑点，取 $X$ 的局部参数 $(u_1,\ldots,u_d,z)$，要求 $z=0$ 正好切出 $Y$，且其余参数与 $Y$ 的参数图一致。若 $\omega$ 的拉回系数是 $a(u,z)$，则须有在中心解析的 $f$，在表达式定义域上 $f(u,z)=z\,a(u,z)$，满足 $f(0,0)\ne0$。子形式在这张图的系数须为 $f(u,0)$。采用 $du_1\wedge\cdots\wedge du_d\wedge dz/z$ 的顺序，无额外换位符号。该条件对一般点处的**每个**相容图成立，并要求至少有一张这样的图。[核验](../output/projection/audit/Form.txt#L647-L689)给出中心值唯一、极点不可去和子形式非零。每层的父表达式在所有子分量上使用同一份。形式的唯一性固定整个实内点的定向，量化满足全部子要求的所有形式类。

## 对应范围与判断

* ABL 的实内点要求在本候选中用光滑嵌入流形实现。取实内点在先，不删除奇点或低维实开片。定向检验是所有可用的局部半空间图上的条件，未额外断言每个奇点有这种图。若仅要求拓扑流形，仍有[独立否证](../output/projection/audit/AllSizes.txt#L440-L455)。
* 实半代数集若是其同维流形内点的闭包，则按通常半代数维数有该维数。本单元未另行实现一般半代数维数和该等价定理。所用图册是附录本身要求的必要条件。
* 复光滑点按开邻域上的解析浸入参数化定义。一般点、极点以外的全纯性和坐标表达式均明确量化。特征零下，函数域由仿射坐标生成，微分也由它们的微分生成。这是采用上述分式外积表示的数学理由。对每个初始 Grassmannian，[与函数域 Kähler 顶次形式的比较](FieldForm.md)已给出显式双射。一般奇异后代上的比较、概形光滑轨迹以及内蕴留数的等价尚未在 Lean 中证明。没有使用正规化后的分支留数或迹。
* 两种正规性约定都由 [PositiveGeometry.recursive](../output/projection/audit/Answer.txt#L226-L229) 导出相同的未定向递归。整个否证不需要先证明某层的规范形式不存在。若改动 P2 或非正规点的处理但仍保留 A.1 及 P1，八维开片造成的矛盾仍在。若改为先剔除某些实点再赋值，见[取集比较](TwelvePatch.md)。

## 上游核对

本端使用 [Tau Ceti e0e414ce](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/Manifold/Orientation/Lift.lean#L50-L68) 的 `OrientationLift`、图中符号和 [signBasis](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Orientation/Basis.lean#L56-L85)，连同其[射影仿射图](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Projectivization/AffineChart.lean#L68-L92)。版本、Apache-2.0 许可和缓存核验见[依赖](Projection.md)与[散列表](../output/projection/audit/Upstream.tsv)。Mathlib 直接提供光滑流形、解析函数、Fréchet 导数、行列式、消失理想和整闭性。

沿 [GDM 微分同胚定向](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Diffeomorphism/Orientation.lean) 的上游导入定位到 Tau Ceti 的基础对象，故无需移植球面和同痕理论。[OpenAI 微分形式](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/DifferentialForms/Manifold/Basic.lean) 的定义处理实赋范空间上的复值光滑形式，未直接给出奇异代数簇上的有理表达式和对数极点。[YonedaAI 示例](https://github.com/YonedaAI/math-qg-representation-library/blob/82a8e3c499d3fef0b470e928b143f082cd99aa1b/lean/QGRep/Topics/PositiveGeometries.lean) 用整数端点记区间的留数，不能直接处理本题的复除子。复查本端现有三家查重记录、24,807 条 GDM 标题索引与候选源码，未找到可直接导入的 ABL 全维递归定义。这是本次检索范围内的判断。

## 一致性检验

* [反转定向](../output/projection/Projection/Reversal.lean)先在[商形式](../output/projection/Projection/Opposite.lean)上证明取负良定义且对合，验证解析延拓和右置对数留数同时变号。对每个子分量递归反向，利用对合把反向后的任一竞争形式带回原方向的唯一性要求。[结果](../output/projection/audit/Reversal.txt#L84-L95) 对任何维数和两种正规性读法成立。
* [任意实射影点](../output/projection/Projection/PointGeometry.lean)由一组一次实齐次方程切出。在每个非空图上，求值把其坐标环同构到复数域。构造空有序基的[零维定向](../output/projection/Projection/PointChart.lean)和反向定向。[正向实例](../output/projection/audit/Point.txt#L136-L150)证明规范形式分别是 $+1$ 和 $-1$，且两个商类不同。此例检查基例的可满足性。
* [解析性](../output/projection/Projection/AnalyticPull.lean)在任意光滑参数化和任意有效仿射截面上检验坐标比值、导数和行列式。由此在表达式的有效域上全纯，任意可微换参都给出相应 Jacobian 因子。故[真实简单极点](../output/projection/audit/Analytic.txt#L73-L77)必在表达式的有效域以外。反向包含无需成立，表达式允许可去的分母。
