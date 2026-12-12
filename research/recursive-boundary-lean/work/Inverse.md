# 行参数的显式逆

## 与原稿的关系

[统一稿 §2](../input/four-wall.tex) 在四个开口为零处用秩计算和逆函数定理识别局部图，§4 另需在第四个开口为正时控制同一前三层。这里用同一套有理公式覆盖两种情形。Lean 的矩阵索引从零开始，下文沿用原稿从一开始的行标签。

将四行标架的列按 $(1,2,7,8\mid3,4,5,6)$ 排列，记前后两块为 $P,F$。若 $\det P\ne0$，四平面的图坐标为 $y=P^{-1}F$。设第 $i$ 行是固定向量 $(b^P_i,b^F_i)$ 与四个固定方向的线性组合之和，系数为行向量 $u_i$，方向由两个 $4\times4$ 矩阵 $L^P_i,L^F_i$ 的同序行配成。于是

$$
P_i=b^P_i+u_iL^P_i,\qquad
F_i=b^F_i+u_iL^F_i,\qquad
M_i(y)=L^F_i-L^P_i y.
$$

固定 $y$ 后，$P y=F$ 的第 $i$ 行等价于 $u_i M_i(y)=b^P_i y-b^F_i$。若 $\det M_i(y)\ne0$，则 $u_i=(b^P_i y-b^F_i)M_i(y)^{-1}$。得到两套互逆公式，其精确开域如下。

* 参数侧要求 $\det P(u)\ne0$ 和四个 $\det M_i(y(u))\ne0$。
* 图像侧要求四个 $\det M_i(y)\ne0$ 和 $\det P(u(y))\ne0$。

两个开域允许为空。具体的正参数实例负责验证它们非空。

## 实际标架

[独立参数](../output/lean/Boundary/Parameter.lean) 对每一行分别选标签 $3,6,7,10$ 为固定系数一的列。与外部矩阵相乘后，前两行可变项为 $z_1,z_2,z_4,z_5$，后两行为 $z_1,z_2,z_8,z_9$。因此四个系统只有两种系数矩阵。设 $Y$ 是乘积标架。在 $\det P\ne0$ 时，由 [Schur 补](../output/lean/Boundary/Basis.lean)，

$$
[Y;Z_{I_i}]=\det P\cdot\det M_i(y),\qquad
I_1=I_2=1245,\quad I_3=I_4=1289.
$$

当外部矩阵的前八行组成单位阵时，$[Y;Z_{3456}]=\det P$。[正性证书](../output/lean/Boundary/RowPositive.lean) 在严格核心和非负开口下给出这三个括号均严格为正，故参数始终位于同一张图内。这里 $1245$ 和 $1289$ 仅作主元检验，实际递归的四个括号仍是原稿的 $1234,1256,1278,129(10)$。

## Lean 接口

* [Inverse](../output/lean/Boundary/Inverse.lean) 中 `Boundary.Pivot.Family.row_equation` 无可逆性前提。`inverse_forward` 和 `forward_inverse` 分别使用 `Good` 与 `Target`。
* [Flatten](../output/lean/Boundary/Flatten.lean) 将图坐标展平为 $\mathrm{Fin}\,4\times\mathrm{Fin}\,4\to\mathbb R$。[GraphMap](../output/lean/Boundary/GraphMap.lean) 给出双向的逐坐标分式表示。
* [FamilyChart](../output/lean/Boundary/FamilyChart.lean) 的 `coordEquiv` 和 `bichart` 把两侧连续性、双向公式与逐坐标的无极点有理表示合并。`rat_forward` 仅要求 $P(u)$ 的行列式在指定集合上处处非零，允许在逆映射失效处继续使用正向有理表示。
* [RowFamily](../output/lean/Boundary/RowFamily.lean) 的 `rowFamily_forward` 连接一般矩阵公式与 $\operatorname{rowspan}(CZ)$ 图中的实际标架，`rowFamily_good` 验证开域条件。它本身不作复闭包的分量识别，也不代替真实边界或 A.1 的内点运算。

## English

Fix the pivot columns $1,2,7,8$ and the free columns $3,4,5,6$. The graph matrix $y=P^{-1}F$ satisfies $P y=F$. In the independent row parameters, the latter equation separates into four linear systems $u_i(L^F_i-L^P_i y)=b^P_i y-b^F_i$. Their inverses are regular wherever the indicated determinants do not vanish. For this sparse family, two auxiliary ordered brackets test all four systems by the Schur complement. Together with the physical denominator they stay positive for every strict core with nonnegative openings. Thus the same rational chart covers the closed four-wall family and its fourth-wall deformations. The additional steps identifying divisors and the real boundary regions still have to be made in the ABL recursion.

## 上游核对

* 直接引用 [Mathlib 的矩阵乘法](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Matrix/Mul.lean)、[矩阵逆](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean)和[矩阵拓扑](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Instances/Matrix.lean)。锁定提交 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`，Lean 4.37.0-rc1，[Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/LICENSE)。矩阵逆恒等式需要行列式为单位，在实数域等价于非零。最初的连续性证明使用 `continuousAt_matrix_inv`。后续改用已建立的 `RatOn.continuousOn`，直接复用代数延拓需要的分式表示。
* [OpenAI AffineCharts](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Grassmann/AffineCharts.lean) 采用商图表示的仿射概形与测试概形。`grassmannAffineChartHomEquiv` 的目标是商图点分类，仍需证明上述实标架的四个线性系统。其仓库锁 Lean 4.34.1，Lean 源码为 Apache-2.0。未导入该仓的题面。
* [GDM PluckerChart](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerChart.lean) 的 `pluckerNormalize_mul` 与 `existsUnique_isPluckerNormalized_in_glOrbit` 对选定可逆子矩阵做标架归一化。其 [AffineChart](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Grassmannian/AffineChart.lean) 在概形层面处理仿射空间图。两项均需另做行依赖的方向集合与参数开域。
* [Tau Ceti Graph](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Grassmannian/Graph.lean) 在 Hausdorff 拓扑域上给出标架商拓扑的 `isOpenEmbedding_graph` 和 `graphChart_frameSpan`。它的标准列顺序为主元在前，自由列在后。这里需先对 $1278\mid3456$ 排列列标签，另外证明独立行族的开域和逆。核对版为 GDM 所锁的 Lean 4.36.0，[Apache-2.0](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/LICENSE)。
* GDM [Grassmannian.Graph](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/Graph.lean) 讨论子空间邻接图，涉及组合意义的图。该版 Lean 4.36.0，Apache-2.0。另查 [Anthropic formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 的文件树，按 Grassmannian、Plucker、AffineChart 等未找到对应模块。上述检索只覆盖已查的提交和声明。

## 核验

以 UTC 计。2026-12-12 03:28 首次通过 `Boundary.Inverse`，Lake 报告模块编译时间 2.4 秒。最初将具体矩阵的连续性直接写在 `GraphMap` 时，内核转换检查长时间未返回。该次编译经协调于 03:38 中止，退出码 143。旧源码仅在 [draft](../draft/inverse/GraphMap-original.lean) 保留。后续版本将取逆连续性与开集判别分开，前者在一般矩阵阶数上证明，后者只需有限族连续函数。矩阵展平单独置于轻量模块。

03:46，`Boundary.Flatten` 以 `Boundary.Chart` 为唯一直接依赖，实际构建 7.8 秒。分离这一步允许不依赖图逆的标架闭包、反射和秩方程各自复用同一坐标顺序。

03:52 接续点。Owner 更新资源安排后停止了个人编译。本项共 463 行正式 Lean 源码，均为本单元实现，其中 `Inverse` 和 `Flatten` 共 135 行已通过增量构建。新版 `GraphMap`、`FamilyChart` 与 `RowFamily` 共 328 行尚未核验。上面的接口描述是这些源码的目标，只有已构建模块取得了 Lean 检查结果。本项的 [类型与传递公理查询](../draft/inverse/Audit.lean) 尚待主端统一运行。替代方案 [Regular](../draft/inverse/Regular.lean) 直接由有理坐标的连续性构造开域，未核验，与 `GraphMap` 及 `FamilyChart` 声明重叠，不同时导入。建议按 `GraphMap`、`FamilyChart` 的顺序独立核验，`PivotTest` 和 `RowPositive` 可用后再核 `RowFamily`。


04:26 的主端修订。为压缩共享编译，把 [Regular](../draft/inverse/Regular.lean) 中共用实分式的方案拆为 [GraphMap](../output/lean/Boundary/GraphMap.lean) 与 [FamilyChart](../output/lean/Boundary/FamilyChart.lean)，原先抽象阶数的[连续性证明稿](../draft/inverse/GraphMap-continuity.lean)与[图组合稿](../draft/inverse/FamilyChart-continuity.lean)均保留。两套证明所用开域相同。正向图连续于 $\det P\ne0$，逆向图连续于每个 $\det M_i\ne0$ 的交。用 Mathlib 的 `ContinuousOn.isOpen_inter_preimage` 交叉取逆像即得两侧开集。这个调整省去 84 行和一套独立的矩阵取逆连续性证明。`PivotTest` 与 `RowFamily` 已分别在 8.2 秒、2.3 秒内通过增量检查。后续构建总表见 [状态](STATE.md)。

04:33 UTC 通过改写后的 `Boundary.GraphMap` 与 `Boundary.FamilyChart`。Lake 分别报告 12 秒和 9.6 秒。`Boundary.Factor` 与 `Boundary.RowOrthant` 在下一次单独排队中分别用 8.8 秒和 2.3 秒通过。更早的矩阵连续性长编译没有重放。
