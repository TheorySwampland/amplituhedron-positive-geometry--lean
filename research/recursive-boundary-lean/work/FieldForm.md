# 初始目标的有理顶次形式

## 核验结论

取 $k\ge1$ 和任一列位置排列 $e$。令 $d=4k$，$X=\operatorname{Gr}(k,k+4)_{\mathbb C}$，$A=\mathbb C[u_1,\ldots,u_d]$，$K=\operatorname{Frac}A$。补充工程的 [comparison](../output/projection/Projection/Form/Bijection.lean) 构造双射
$$
  \mathrm{RationalForm}(d,X)\ \simeq\ \bigwedge_K^d \Omega^1_{K/\mathbb C}.
$$
左侧是[本地 P2 定义](Canonical.md)原先采用的商类型。右侧的 $A$ 由 $e$ 选定的实际 Plücker 图坐标环通过[复代数同构](../output/projection/audit/Field.txt#L237-L244)取得。该图是稠密开集。双射在表达式上是向函数域代入坐标比值，取通用微分与最高外积。其[实测性质](../output/projection/audit/Field.txt#L378-L406)包含满射、单射、非零判据和方向反转时变号。没有赋予左侧额外的模结构。

## 证明对应

* [Field](../output/projection/Projection/Form/Field.lean) 将多项式的微分基局部化到 $K$。外幂基由大小为 $d$ 的 $d$ 元集子集标号，只有一个元素。取这项系数给出线性同构，分解外积的系数是代数偏导行列式。
* [Scalar](../output/projection/Projection/Form/Scalar.lean) 中 `Rep S f r` 使用同一多项式等式 $p=rq$ 和 $p(u)=f(u)q(u)$，并在 $S$ 上要求 $q(u)\ne0$。同一有理函数在两个有效域的交集上逐点相等。在非空解析开集上的函数值反过来决定域元素。
* [Differential](../output/projection/Projection/Form/Differential.lean) 先按多项式归纳计算每个坐标方向的 Fréchet 导数，再对上述两个等式分别求导。商法则和行列式展开给出解析 Jacobian 与代数偏导行列式的同一表示。
* [Graph](../output/projection/Projection/Form/Graph.lean) 构造全部复图参数化的开嵌入和解析浸入。用单列替换的 Plücker 坐标恢复参数。每个复点都有定义中要求的光滑图。
* [Density](../output/projection/Projection/Form/Density.lean) 限制齐次多项式到任一非空解析开集，利用解析恒等定理、图的 Zariski 开性和不可约性向全簇延伸。因此相对 Zariski 稠密开集在每张解析图的每一点附近出现。[rational_iff](../output/projection/audit/Field.txt#L294-L300) 将初始目标上的有效条件化为定义域非空。
* [Symbol](../output/projection/Projection/Form/Symbol.lean) 在图上按每一项的原始枢轴计算 Kähler 外积。两个分母因子均在域中非零。[pull_rep](../output/projection/audit/Field.txt#L310-L318) 在表达式有效的整个图上比较系数。结合任意图上的解析换参公式给出[相等和非零的双向判据](../output/projection/audit/Field.txt#L339-L355)。
* [Bijection](../output/projection/Projection/Form/Bijection.lean) 对任一域元素取 $p/q$，用单列替换坐标形成唯一有非零分子可能的一项，拉回的 Jacobian 为一。由此得到满射，且 `opposite` 对应代数负号。

## 范围和上游

本比较适用于**初始复 Grassmannian**。任意奇异后代、概形光滑轨迹的等价、内蕴留数与解析定义的完整比较仍需单独工作。该比较不改变 [A.1 否证](ProjectiveA1.md)的任何环节，也不声称存在满足留数和递归要求的规范形式。

直接使用锁定 Mathlib [多项式微分基][poly]、[局部化实例][loc]、[基的局部化][basis]和[外幂基][ext]，另用其解析延拓、分式域、理想商与行列式接口。[审计前段](../output/projection/audit/Field.txt#L114-L177)列出关键上游声明及公理。本批没有移植新外部代码。复查 GDM 的 [KaehlerExterior][gdm] 给出的外微分与二向量配对、[KaehlerDivisor][div] 的曲线微分背景、[RationalDifferential][rat] 的微分域背景，均未直接提供多元图上与解析 Jacobian 的比较。OpenAI 实光滑微分形式、三方查重与许可见[前次核对](Canonical.md#上游核对)。

**English.** For every $k\ge1$ and every ordered pivot chart of the complex target Grassmannian, the quotient of rational expressions used in the local canonical-form predicate is in bijection with the top exterior power of Kähler differentials of that chart's fraction field over $\mathbb C$. Substitution of the Plücker ratios and universal differentiation realize the bijection. It detects nonzero classes and takes orientation reversal to negation. This comparison concerns the initial target. It leaves open the general comparison for singular descendants and the intrinsic residue convention.

[poly]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Kaehler/Polynomial.lean#L61-L102
[loc]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Etale/Kaehler.lean#L61-L64
[basis]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Localization/Module.lean#L109-L124
[ext]: https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/ExteriorPower/Basis.lean#L48-L127
[gdm]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Foliation/KaehlerExterior.lean
[div]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/FunctionField/KaehlerDivisor.lean
[rat]: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/DifferentialGalois/RationalDifferential.lean
