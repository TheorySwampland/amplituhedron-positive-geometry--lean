# 外部数据与两个平面开片

## 计算

[复核稿中的整数矩阵](../input/amplituhedron-update.md#independent-certificate)使用一基标签，Lean 索引从零开始。删去 $i<j$ 的行后，剩余八行按升序排列。所求行列式为 $j-i$，和标签原点无关。

[MinorCertificate](../output/lean/Boundary/MinorCertificate.lean) 对任意交换环和任意 $(n+1)\times n$ 矩阵 $M$ 证明一个无除法的关系。记 $D_i$ 为删去第 $i$ 行的行列式。若 $\sum_r c_r M_r=0$，则

$$
c_j(-1)^iD_i=(-1)^jc_iD_j.
$$

将单位列 $e_i$ 放在 $M$ 左边，沿该列展开得 $(-1)^iD_i$。用行的线性组合替换第 $j$ 行，行列式乘以 $c_j$。新行是 $(c_i,0,\ldots,0)$，沿这行展开得右边。`exists_omit_pair` 证明所有严格递增的选行都能表示成两次删行。这里包含有序性，不存在任意置换引入的额外符号。

[Sample](../output/lean/Boundary/Sample.lean) 对 `Boundary.sample` 的十行用

$$
\sum_{r=0}^9 (-1)^r(a-r) z_r=0.
$$

先令 $a=9$，删去系数为零的末行，剩下九行。删去其中最后一行的行列式为 $1$，从而删去原矩阵第 $i$ 和第 $9$ 行得 $9-i$。再令 $a=i$，先删去第 $i$ 行，原矩阵第 $j$ 行的索引变成 $j-1$。同一关系式约去非零因子 $9-i$ 后得到 $j-i$。这同时覆盖全部 $45$ 个子式，无需展开 $8!$ 个排列。

## 开性

[Normalize](../output/lean/Boundary/Normalize.lean) 将 $Z$ 的前八行记作 $B$，并取 $Z B^{-1}$。任一有序最大子式乘以 $1/\det B$，前八行变成单位阵。坐标系依赖原始外部数据，在 $\det B\neq 0$ 上连续。商去前两个中心方向后，末两行各自的后六个坐标由 `leafNine`、`leafTen` 给出，和为 `externalLeaf`。

[OpenData](../output/lean/Boundary/OpenData.lean) 与 [ClosedData](../output/lean/Boundary/ClosedData.lean) 的目标是在全部 $80$ 个外部坐标中保留一个邻域，并在同一组外部数据上使用两个不同的八维图坐标开片。开口 $t>0$ 的一片同时测试可达的叶向量分解和横截判别式。开口 $t=0$ 的另一片用于多项式延拓。实际递归所属、第三层边界的两侧和第四层的维数，须由几何模块另证。

**English.** For the displayed external data, deleting two rows $i<j$ leaves the ordered determinant $j-i$. The proof uses the row relation with coefficient $(-1)^r(a-r)$ at row $r$ and two successive cofactor comparisons. Right multiplication by the inverse leading block normalizes the matrix continuously and scales all ordered maximal minors by the same positive factor. The open and closed fourth-wall charts use different centers in the eight plane coordinates and the same ambient eighty-dimensional external parameter space. Membership in the real boundary of the third recursive pair still needs both an inclusion and an exclusion argument.

## 上游

* 项目使用 [Mathlib 31ce06ea](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8)，Apache-2.0，工具链 `leanprover/lean4:v4.37.0-rc1`。直接调用 [行列式](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean) 的 `det_updateRow_sum`、`det_succ_column_zero`、`det_succ_row` 和 [拓扑](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Instances/Matrix.lean) 的 `continuousAt_matrix_inv` 等。
* Google DeepMind [PluckerDuality](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerDuality.lean) 处理任意域中正交补与补子式的符号比例。它依赖 TauCeti 的外幂配对、行列式和秩。此处只用一条行依赖推导比例，并由首块直接定标。[PluckerChart](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerChart.lean) 在行空间的左乘轨道上归一化。此处在外部矩阵的右侧分解，另须实连续性。两者原仓为 Lean 4.36.0、Apache-2.0，本模块未移植。
* OpenAI [NormalizedGrassmannian](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/NormalizedGrassmannian.lean) 把归一化矩阵与概形参数点相接。原仓 Lean 4.34.1、Lean 源码 Apache-2.0。本模块要求实拓扑下的连续性与有序子式系数。查阅 [Anthropic formal-math 6bb031d7](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 的公开索引时未见这组振幅体数据的直接证明。该仓各项目分别锁定工具链，根目录许可为 Apache-2.0。

## 核验

**03:51 UTC 移交状态。** `MinorCertificate`、`Sample`、`Normalize` 三模块已编译，位于提交 `95e3007`。`OpenData`、`ClosedData` 两模块共 186 行，已写出证明源码，**未编译、未核验**。交错核的一般化也仅保留为草稿。按最新资源安排已停止分支自行编译，类型与传递公理由主端集中验收。

2026-12-12 03:44 UTC，主端在 `output/lean` 运行 `../../work/check lake build Boundary.Sample Boundary.Normalize`，通过。增量日志显示 `Sample` 1.9 秒、`Normalize` 6.2 秒，`MinorCertificate` 已构建并复用。三模块净新增 318 行。按实测使用 `attribute [local irreducible] Positive Matrix.det` 保持大阶行列式不展开。该局部属性只控制 elaboration，前述正性仍为所有严格递增选行子式为正的同一定义。

* `sample_minor` 的参数是 `i j : Fin 9` 和 `i ≤ j`，删除的原始行是 `i.castSucc`、`j.succ`。右端为 `(j.succ.val : ℝ) - (i.val : ℝ)`。`sample_positive` 的类型为 `Positive sample`。
* `headBlock_normalized`、`normalized_mul_headBlock` 和 `normalized_positive` 对任意 $(n+2)\times n$ 实矩阵只假设 `Positive Z`。`continuousAt_normalized_of_ne` 只假设首块行列式非零。`leafNine_sample`、`leafTen_sample`、`externalLeaf_sample` 计算原始样本在该图中的坐标。

两份未核验源码分别将已经核过的局部输入拉回 $Z$ 的原始矩阵空间。

* `openData_joint` 取 [Reach](../output/lean/Boundary/Reach.lean) 的 `eventually_graph` 和 [Transversal](../output/lean/Boundary/Transversal.lean) 的 `Valid.eventually`。前者给出 $t>0$ 的分解，后者给出两个图主元与负判别式。图坐标 $g$ 对应末两列为单位阵的两行标架 `graphFrame g`。将 `frameOf D₀ g` 的末两列归一化就得到它。
* `closedData_joint` 取 [ClosedLeaf](../output/lean/Boundary/ClosedLeaf.lean) 的 `eventually_closed_graph`，第四个叶比值可变，$t=0$。该片围绕 $D_1$，与 $t>0$ 时围绕 $D_0$ 的片不同。`bothData_rectangle` 目标是取两个外部邻域的交，得到同一非空正数据开集以及两片固定图坐标开集。`RealZariskiOpen.meets_bothData` 接 [Generic](../output/lean/Boundary/Generic.lean) 的非空实 Zariski 开集相交定理。这里没有假设或证明所有正矩阵均有这两片。

完整类型与传递公理的复查入口为 [CheckCore.lean](../draft/sample/CheckCore.lean) 和 [Check.lean](../draft/sample/Check.lean)。独立的交错核坐标草稿见 [draft/sample](../draft/sample/README.md)。
