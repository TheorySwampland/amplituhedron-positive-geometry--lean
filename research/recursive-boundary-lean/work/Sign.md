# 从实边界到不可约分量

[统一稿 §2.2](../input/four-wall.tex#L191-L206) 与 [10884f6 主证明 §2](../input/attempt/proof.md#L47-L52) 需要逐层证明所选分量对整个实边界极大。[Sign.lean](../output/lean/Boundary/Sign.lean) 使用 [Affine.lean](../output/lean/Boundary/Affine.lean) 的仿射定义。下面所有内点均在母簇全体实点中取得，包括奇异实点。复维数通过多项式环的素谱上余高度计算。

## 判据

设 $P$ 为 $\mathbb C[x_i]$ 的素理想，$S\subset V(P)(\mathbb R)$ 由有限个实多项式的符号决定。写 $B=S\setminus\operatorname{int}_{V(P)(\mathbb R)}S$，$I(B)$ 为在 $B$ 上消失的所有复系数多项式。

* `finiteSigns_iff_basicUnion` 对应 ABL §2.1 在仿射坐标中的半代数约定。每个有限符号表等价于若干组等式和严格正不等式的有限并。证明将负号换成相反多项式的正号，并仅保留在区域内实现的符号组合。反向把有限并里的多项式汇总到同一有限表。该等价处理仿射坐标，射影齐次条件的换图另行核对。
* `FiniteSigns.boundary_strict` 证明 $P\subsetneq I(B)$。把每个符号多项式的系数从实数嵌入复数，再去掉属于 $P$ 的多项式。剩余多项式的乘积不属于 $P$，空积也满足这一结论。如果乘积在 $x\in S$ 不消失，所有剩余符号在 $x$ 附近保持不变。被去掉的符号在母簇实点上恒为零。因此 $x$ 是相对内点，乘积就在整个 $B$ 上消失。该证明只用有限符号和包含关系，允许 $S$ 为空。
* `RegularRegion.boundary_strict` 从 A.1 必要条件中取出上述两个假设。它使每层都能用同一判据。
* `RegularRegion.component` 设 $\dim V(P)=n+1$，另给素理想 $Q$ 满足 $I(B)\subseteq Q$ 与 $\dim V(Q)\ge n$。由严格包含 $P\subsetneq Q$，余高度至少下降一。两端的维数迫使它恰好下降一。若存在素理想 $J$ 使 $I(B)\subseteq J\subsetneq Q$，则 $P\subsetneq J\subsetneq Q$ 迫使余高度至少下降二，矛盾。因而 $Q$ 是 $I(B)$ 的极小素理想，给出实际代数边界的余维一不可约分量。

此判据留下两个几何输入。需要具体的实边界点及其复消失理想来证明 $I(B)\subseteq Q$，并需要独立的维数下界。识别分量后还须执行 A.1 的相对内点再闭包，判据本身不构造子区域。证明不使用 A.2 正规性、定向或留数。正外部数据的欧氏开集与 Zariski 一般量词由其它模块处理。

**English.** In one affine chart let $P$ be the complex prime of the parent, and let $B$ be its real region with its relative interior removed. Multiplying the finitely many sign polynomials whose complexifications lie outside $P$ gives an element of $I(B)\setminus P$. A prime $Q$ containing $I(B)$ with coheight at least $n$ is therefore minimal over $I(B)$ when $P$ has coheight $n+1$. This proves the component criterion for the actual real boundary. One must still supply the inclusion and the coheight lower bound for the chosen $Q$, then identify the region induced on it.

## 依赖

本模块直接使用锁定的 [Mathlib 31ce06ea](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) 和 [Apache-2.0 许可](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/LICENSE)。关键引理是 [MvPolynomial.map_eval](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/MvPolynomial/Eval.lean#L379-L381)、[MvPolynomial.continuous_eval](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Algebra/MvPolynomial.lean#L31)、[Ideal.IsPrime.prod_mem_iff](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Ideal/Operations.lean#L1025-L1028)、[Order.coheight_add_one_le](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Order/KrullDimension.lean#L306-L315) 与 [Order.coheight_le_coe_iff](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Order/KrullDimension.lean#L436-L437)。

2026-12-12 UTC 对照本地公开索引和上游源码。下列项目均未作为本模块的传递依赖。

* [OpenAI 231fff3d 的边界有限 Nash 覆盖](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/SymmetricDomains/SemialgebraicBoundaryFiniteNash.lean#L170-L174) 处理 $\overline U\setminus U$，对已闭的 $S$ 取这个差集会得到空集。这里需要的是 $S\setminus\operatorname{int}_{V(P)(\mathbb R)}S$ 的复消失理想。该工程锁 Lean 4.34.1、Mathlib `d13f23b7`，Lean 源码为 [Apache-2.0](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/LICENSE)。
* [GDM 6fbdced1 的实代数维数](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/RealAlgebraic/Dimension.lean#L270-L279) 给出非空开半代数集在整个欧氏空间中前沿的实维数上界。[SignPatterns](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/RealAlgebraic/SignPatterns.lean) 研究严格符号模式计数。本判据需兼顾恒零符号和奇异母簇中的相对内点。所查工程锁 Lean 4.36.0、Mathlib `fc4f59e5`，为 [Apache-2.0](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/LICENSE)。
* [Anthropic 6bb031d7](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 的文件树未命中 `Semialgebraic`、`RealAlgebraic` 或 `AlgebraicBoundary`，代码采用 [Apache-2.0](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/LICENSE)。本次排查限于所列版本、公开索引和相关声明。

## 射影过渡草稿

[draft/sign/Projective.lean](../draft/sign/Projective.lean) 单列未编译的射影过渡。此稿与主链隔离。目标是沿 [graphFrameIn](../output/lean/Boundary/Necessary.lean) 乘任意基矩阵后所得的各 Plücker 子式，把 ABL §2.1 中齐次等式和严格不等式的有限并拉回为 `FiniteSigns`。给定一组齐次符号条件，同一个非零实缩放因子作用于这一组中的全部多项式，负缩放对奇数次条件的影响随之保留。草稿将以所有原子多项式与所有截面坐标的符号作为有限表，用 [IsHomogeneous.eval_smul](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L345-L347) 和 [RingHom.map_det_submatrix](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L325-L328) 处理代入。尚需独立核验，亦未处理一般射影边界分量的完整换图。

查阅的 GDM [PluckerChart](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerChart.lean) 和 [ProjectiveZariski](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Variety/ProjectiveZariski.lean) 分别提供行空间图与射影零点闭包接口，未在这两份文件中找到对同一实缩放因子作齐次不等式组拉回的声明。
