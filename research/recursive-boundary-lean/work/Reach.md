# 两个叶标架开集

本节对应[自足稿第 4、5 节](../input/four-wall.tex)、[原稿关于实内点的第 2、4 节](../input/attempt/work/real-interior.md)与[复核中的两组标架](../input/amplituhedron-update.md#missing-real-fiber)。Lean 使用 `Boundary.Reach` 命名空间及从零起的下标。只在实坐标中计算。第四道墙打开和关闭时各有一个显式局部截面，可分别用于第三层实边界的可达性和第四层复闭包的多项式延拓。

## 坐标

以正外部矩阵的前八行为基，商掉最前两个方向。设第九、第十行的六个投影坐标是 $u,v$。前三个叶向量为 $e_{2i}+x_i e_{2i+1}$，其中 $i=0,1,2$。第四个向量为 $u+r v+t e_5$。令 $a=u+rv$，$D_i$ 是二行标架 $D$ 的第 $i$ 列，$w_i$ 是权矩阵 $W$ 的第 $i$ 列。设 $[b,c]=b_0 c_1-b_1 c_0$。

$$
D_{2i}=w_i+a_{2i}w_3,\qquad D_{2i+1}=x_iw_i+(a_{2i+1}+t\,\mathbf1_{i=2})w_3.
$$

相应形式化定义见 [Leaf.lean](../output/lean/Boundary/Leaf.lean) 和 [ClosedLeaf.lean](../output/lean/Boundary/ClosedLeaf.lean)。两者均要求 $W$ 的所有有序二阶子式严格正，各 $w_i$ 的首分量严格正，各 $x_i$ 严格正，且 $[D_4,D_5]>0$。因此后二列确为基。

## 打开第四道墙

固定 $r=1$，允许 $t>0$ 变化。记

$$
R_i=a_{2i+1}D_{2i}-a_{2i}D_{2i+1},\qquad b_i=[D_{2i},D_{2i+1}].
$$

前两组残差列共线等价于 $[R_i,w_3]=b_i$，其中 $i=0,1$。由 [LeafInverse.lean](../output/lean/Boundary/LeafInverse.lean) 的 `solve_spec` 和 `pair_eq`，可以先解出 $w_3$，再恢复前三个权向量及前两组比例。

$$
w_3=\frac{b_0 R_1-b_1 R_0}{[R_0,R_1]},\qquad w_i=D_{2i}-a_{2i}w_3.
$$

第三组由 `basis_eq` 解得 $x_2=[D_5,w_3]/[w_2,w_3]$ 及 $t=[w_2,D_5]/[w_2,w_3]-a_5$。在复核给出的 $W$ 处，$[R_0,R_1]=6144$，$[w_2,w_3]=8$，$[D_4,D_5]=68$，$x_i=1$ 且 $t=1/2$。[Reach.lean](../output/lean/Boundary/Reach.lean) 的 `eventually_reachable` 给出联合欧氏邻域内的真实分解。$a$ 的六个坐标和 $D$ 的十二个实数均可变化。

## 关闭第四道墙

固定 $t=0$，允许 $r>0$ 变化。除前述两条方程，还需要 $[R_2,w_3]=b_2$。代入已解出的 $w_3$，得到

$$
K(r)=b_0[R_2,R_1]-b_1[R_2,R_0]-b_2[R_0,R_1]=0.
$$

各 $R_i$ 对 $r$ 都是仿射函数，`Closed.mix_quad` 给出 $K(r)=Ar^2+Br+C$。取复核给出的 $W'$，即两行为 $(1,1,1,1)$ 和 $(0,1,2,4)$ 的矩阵。对应 `D₁` 的 $K(r)=64(1-r^2)$，$[R_0,R_1]=384$，$[D_4,D_5]=16$。由 `Closed.compatible`，分支 $r=(-B-\sqrt{B^2-4AC})/(2A)$ 正好选到 $r=1$，且在一个邻域内连续。各严格符号在那里仍成立。`eventually_closed_reachable` 的邻域允许 $u,v,D$ 同时变化。

## 八维图

`Graph` 是四个二分量实列向量。对每个基准标架固定最后两列，用任意图坐标给出前四列。由 `frameOf_graphOf` 和 `graphOf_frameOf`，这一步保留全部八个自由实坐标。经 `graph_eventually` 拉回两个邻域，得 `eventually_graph` 和 `eventually_closed_graph`。这是开集上的参数分解。它们本身不判断所属的递归分量、欧氏边界、无实补全或 A.1 的失败。

**English statement.** Near the first reference frame the fourth ratio is fixed at one, while the positive wall opening varies. Near the second reference frame the opening vanishes, while the fourth ratio is selected by a simple quadratic root. Both sections vary continuously with the projected external rows and the two-row frame. Fixing the two pivot columns then gives open sets in the eight real graph coordinates of the two-plane. Identifying the relevant recursive boundary and extending the closed-wall family to its complex Zariski closure require separate arguments.

## 复用

* 工程锁定 Lean `4.37.0-rc1` 和 [mathlib `31ce06ea`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8)，沿用 Apache-2.0 依赖。直接复用 [`Matrix.det_fin_two`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L834)、[`quadratic_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/QuadraticDiscriminant.lean#L85)、[`Real.mul_self_sqrt` 与平方根连续性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Real/Sqrt.lean#L148)，以及有限乘积、邻域和实数运算的连续性。二阶消元按列展开可保留所有主元条件。
* 检索 [OpenAI 的公开目录](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/CONTENTS.md)和 [Anthropic 的六个独立工程](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md) 未命中本例的开片构造。GDM PaperLib 的 [Plücker 图](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerChart.lean)给出一般图正规化及行空间识别，需要额外的 TauCeti 图接口。此处复用已有的两列主元计算，直接给出正权分解和连续局部截面。[有界仿射置换](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Matroid/Positroid/BoundedAffine.lean)处理组合基结构，[全非负矩阵](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Matrix/TotallyNonneg/Basic.lean)处理全阶子式的非负性及其保持。这里使用的四个模块没有移植这三家仓库的代码或额外公理。

## 核验

截至 2026-12-12 03:28 UTC，四个模块的增量构建均在单线程共享队列通过。下表只记相应模块在成功一轮的构建时间，不含排队、失败尝试、其它模块或审计。新增源码合计 671 行，另有 [36 行审计入口](../draft/reach/Audit.lean)。这一记录没有把同批其它目标算作通过。

| 模块 | 新增行 | 构建时间 | 主要声明 |
| --- | ---: | ---: | --- |
| `Boundary.Leaf` | 51 | 2.9 s | `Decomposition`、`Reachable`、`a₀`、`D₀` |
| `Boundary.LeafInverse` | 109 | 2.7 s | `solve_spec`、`pair_eq`、`basis_eq`、`decompose` |
| `Boundary.Reach` | 234 | 4.0 s | `decompose_ref`、`eventually_reachable`、`eventually_graph` |
| `Boundary.ClosedLeaf` | 277 | 4.7 s | `Closed.mix_quad`、`Closed.decompose_closed`、`eventually_closed_reachable`、`eventually_closed_graph` |

在本机工程的 `output/lean/` 中，增量构建用 `../../work/check lake build Boundary.ClosedLeaf`。复查类型和传递公理用 `../../work/check lake env lean ../../draft/reach/Audit.lean`。两项分别排队。最终公理核查由本单元集中记录。
