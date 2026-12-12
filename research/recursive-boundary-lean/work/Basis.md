# Grassmann 图

## 核验状态

2026-12-12 03:51 UTC。以主端增量构建的输出为准，时间为 Lake 报告的模块耗时，不含等候资源。

* `Boundary.Basis` 共 133 行，03:45 UTC 编译通过，耗时 2.3 秒。已验证主元重排为偶置换、Schur 补恒等式、坐标不变性与连续性。
* `Boundary.PivotTest` 共 262 行，03:45 UTC 的构建在最后一条 `contains_central_iff` 的集合强制转换处失败，耗时 2.4 秒。已在 258 行显式给出子模成员命题的类型，修订后尚未复编。模块整体不可记为通过。若后续有统一验收，采用其更新记录。
* [审计文件](../draft/basis/Audit.lean)待运行。没有在此处给出未测的传递公理清单。其余五个附属草稿未编译，包括 684 行本地证明、47 行按 TauCeti 改写的 Mathlib 点集接口。草稿均不计入已核验范围。

## 坐标与适用范围

[自足稿 §2](../input/four-wall.tex)在 $[Y;Z_{3456}]\ne0$ 的开图上比较四条物理墙。在前八行组成的基中，按原题的一基标号置 $P=(1,2,7,8)$ 和 $F=(3,4,5,6)$。对实标架 $Y$ 写 $P_Y=Y_P$、$F_Y=Y_F$，并令 $y=P_Y^{-1}F_Y$。$\det P_Y\ne0$ 保证这些坐标有意义。Lean 文件的有限标号为零基。

[Boundary.Basis](../output/lean/Boundary/Basis.lean) 中的 `pivotOrder_sign` 验证重排列的符号。该置换包含两个三循环。用 [Mathlib 的 Schur 补公式](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean#L368-L372)，`det_stack_pivot` 给出

$$
\det\begin{pmatrix}Y\\ L\end{pmatrix}
=\det P_Y\,\det(F_L-P_Ly).
$$

其中 $L$ 是任意实四行标架，实际公式允许 $L$ 降秩。因而用每行的四个可变方向作为 $L$ 时，行消元矩阵的非退化条件可由相应括号测试。`coord_mul_left`、`continuousAt_coord`、`coord_eq_iff` 分别给出坐标的换基不变性、图上连续性及两个非退化标架的换基判据。

[Boundary.PivotTest](../output/lean/Boundary/PivotTest.lean) 中 `lift y` 将 $P$ 的四列补为单位阵。`bracket_denominator` 在第一块八行为单位阵时证明 $[Y;Z_{3456}]=\det P_Y$，不要求它非零。`bracket_ratio` 在非零分母处把商写成归一图标架的括号，`bracket_lift` 则将其改写为不含矩阵逆的四阶行列式。`sourceFrame_finrank` 给出源行空间的维数，`rowSpace_lift_finrank` 给出图上行空间的维数。`rowSpace_eq_lift_iff` 以真正的实线性张成为左端，证明与 $P_Y$ 可逆且 $\operatorname{coord}(Y)=y$ 等价。

设 $B$ 为任意可逆实八阶矩阵。`original_image_chart_iff` 把图中实际像的行空间条件

$$
\exists C,\quad \mathrm{SourceFrame}(C)\ \land
\operatorname{rowspan}(CZ)=\operatorname{rowspan}((\operatorname{lift} y)B)
$$

等价地化为非负源标架条件、$P_{CZB^{-1}}$ 非退化与 $\operatorname{coord}(CZB^{-1})=y$。这里的源条件为所有有序最大子式非负且至少一个严格正。正数据取前八行为 $B$，产生上述归一化。这一步没有假设任意给定的 $CZ$ 满秩。图外点、复代数边界、子区域递归和维数矛盾由其它步骤处理。

**English.** With pivot labels $1,2,7,8$ the physical denominator is the determinant of the pivot block in the normalized ambient basis. Two three-cycles give the positive sign in the Schur complement formula. Equality with the row space of a graph representative forces an invertible pivot block. This identifies the actual projected source in the chart, including the rank test. An arbitrary invertible right change of ambient basis is allowed.

## 复用

2026-12-12 UTC 核对公开版本。工程直接依赖 Apache-2.0 的 Mathlib [31ce06ea](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8)，Lean 4.37.0-rc1。除 Schur 补外，直接使用 [`det_permute'` 与 `det_submatrix_equiv_self`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L215-L229)、[`range_vecMulLinear`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/ToLin.lean#L175-L181) 和 [`Matrix.finrank_span_range_row`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Rank.lean#L595-L598)。没有另引第三方源码。

* GDM [PluckerChart](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerChart.lean#L235-L337) 有一般行归一化和轨道唯一性，但引入 PaperLib 与 TauCeti 的 Grassmannian、Plücker 作用与图接口。其 [SchurComplement](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Matrix/SchurComplement.lean) 涉及广义逆、秩与惯性，[BlockDeterminant](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Matrix/BlockDeterminant.lean) 的相关行列式引理要求子块交换。本题的普通可逆主元可直接调用上述 Mathlib 结果。上游 Lean 4.36.0，Apache-2.0。
* OpenAI [NormalizedGrassmannian](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/NormalizedGrassmannian.lean) 比较仿射商分类态射和归一化矩阵点，需要概形与分类映射接口。这里直接比较实矩阵的行子空间。其 Lean 源码为 Apache-2.0，版本 4.34.1。
* 查阅 Anthropic [formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 公开文件树，未见按 Grassmannian 或 Schur 补命名的直接匹配。没有从此库引入模块。

## 引理扩展

`contains_central_iff` 对任意可逆基矩阵 $B$ 判定 $B$ 的前两行所张子空间是否包含于 $\operatorname{rowspan}((\operatorname{lift} y)B)$。其充要条件是 $y$ 的前两行都为零。因此后两行的八个坐标描述的中心族，与原稿中包含 $U$ 的图内四维子空间完全一致。这个等价本身不推断该族属于第四层或在其中相对开。

## 独立定位

* [实 Grassmann 商拓扑草稿](../draft/basis/PivotTopology.lean)从满秩标架到四维子模的投影定义商拓扑。目标为任意可逆 $B$ 的图嵌入、实际像的逆像公式、中心子空间的充要条件。对应 [TauCeti Graph](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Grassmannian/Graph.lean#L143-L231)，上游采用起始连续主元列及线性无关标架，在任意 Hausdorff 拓扑域证明图为开嵌入。此处先取得固定非连续主元列与有向括号的矩阵恒等式，再直接对原环境空间中的可逆基变换使用 Mathlib 商拓扑。未复制其源码。
* [复闭包草稿](../draft/basis/PluckerTrace.lean)以全部有序四元组为 Plücker 坐标。允许重复指标，重复时子式为零。图坐标由替换一个主元列得到。任意仿射方程可在单位主元图上作齐次延拓，再乘一次主元子式即可使其在图外自动消失。反向由行列式的多项式性拉回。目标 `projective_affine_trace` 是任意实标架族的复齐次闭包在图上的迹与仿射复闭包一致。
* [分量草稿](../draft/basis/ProjectiveComponent.lean)以齐次方程分解检验不可约性，用复 Nullstellensatz 把图上的极小素理想提升至全局不可约分量。目标是在整个边界闭包中极大，允许其他分量完全落在图外。维数以所选非空仿射图的 Krull 维数度量。没有在这里定义有理顶次形式或取留数。
* 还核对 GDM [PluckerIdeal](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/FlagVarieties/PluckerIdeal.lean#L490-L530) 的有向子式重建与 [ProjectiveZariski](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Variety/ProjectiveZariski.lean) 的射影闭包。这两套接口分别依赖 TauCeti 外幂和 PaperLib 射影嵌入、仿射 Zariski 理论。草稿用 [Mathlib 的 Cramer 公式](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Adjugate.lean#L89-L122)、齐次多项式与零点理想，保留与本单元 `Affine.equations` 的直接接口。
* [原环境桥接草稿](../draft/basis/ProjectiveReal.lean)以任意可逆基矩阵 $B$ 统一实 Grassmann 点、复 Plücker 方程与仿射坐标。目标 `actual_component` 让全局复分量实点集在图中的逆像等于 `Affine.realLocus`。实取集运算另接同单元 `Localization` 材料中的开嵌入定理。
* [Mathlib 点集接口草稿](../draft/basis/Grassmannian.lean)最小移植 [TauCeti 等价](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Grassmannian/Basic.lean#L204-L232)，改为四维子空间与实八维环境，保持底层子模不变。其 `Basic.lean` 的 SHA-256 为 `1b030a5df14389be45f737c5eb18c0af28ec21ff9c413f64b1882b1ff3a97277`，上游工具链为 Lean 4.36.0，附 [Apache-2.0 许可证](../draft/basis/TauCeti-LICENSE)。这个等价仅比较域上的点集。

草稿按模块顺序 `PivotTopology`、`PluckerTrace`、`ProjectiveComponent`、`ProjectiveReal` 组织，`Grassmannian` 只依赖第一步及 Mathlib。文件间按移入 `Boundary/` 后的名称导入。它们的数学内容和实际核验状态分别记录，未经编译的文件不构成 Lean 结论。
