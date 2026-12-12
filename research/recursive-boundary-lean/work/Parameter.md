# 四道墙的独立行坐标

[自足稿 §2](../input/four-wall.tex) 通过四次相邻加列给出源矩阵。计算取每行的末端主元，所选列按原文标签为 $3,6,7,10$。除以正主元后，主元子矩阵为 $I_4$，每行剩下中心两项及两个相邻自由项。下文矩阵坐标均从零开始，外部行与源列的标签按原文从一开始。

## 坐标变换

[Parameter.lean](../output/lean/Boundary/Parameter.lean) 中的 `Boundary.Pivot.param` 把 $(a,b,x,t)$ 变为 $u\in\mathbb R^{4\times4}$。以 $i=0,2$ 分组，令 $j=i+1$，则两行为

$$
u_i=(a_i,b_i,x_i(1+t_i t_j),x_i t_i),\qquad
u_j=(-a_j/x_j,-b_j/x_j,t_j/x_j,1/x_j).
$$

先求 $t_j=u_{j2}/u_{j3}$，再求 $x_i=u_{i2}-u_{i3}t_j$，这一步会消去相邻加列的交叉项。由 $t_i=u_{i3}/x_i$ 和 $x_j=1/u_{j3}$ 得到余下变量。中心两项的反解为 $a_i=u_{i0},b_i=u_{i1},a_j=-u_{j0}/u_{j3},b_j=-u_{j1}/u_{j3}$。

* `getA_param`、`getB_param`、`getX_param`、`getT_param` 仅要求四个 $x$ 分量都正。逆向的 `param_get` 要求 $u\in\mathrm{strict}$，即反解的核心满足 $a_i,b_i,x_i>0$ 以及 $b_i a_j-a_i b_j>0$ 对每个 $i<j$ 成立。
* `getT_nonneg_iff`、`getT_pos_iff`、`getT_eq_zero_iff` 给每个开口与独立坐标 $u_{i,\mathrm{opening}(i)}$ 的符号等价，索引依次为 $3,2,3,2$。开域本身允许开口取负值。
* [ParameterOpen.lean](../output/lean/Boundary/ParameterOpen.lean) 的 `isOpen_strict` 证明十六个实参数的域开。`openSource_eq_scale` 表明原始开口矩阵是 $\operatorname{diag}(1,x_1,1,x_3)\,\mathrm{rowSource}(u)$，`scale_det_pos` 确认换基保向。

## 符号检验

[RowPositive.lean](../output/lean/Boundary/RowPositive.lean) 的 `rowSource_sourceFrame` 使用严格核心和四个开口坐标非负，给出满秩非负标架。对任意有序最大子式为正的外部矩阵 $Z$，`rowSource_left_pos` 和 `rowSource_right_pos` 证明两组辅助标签 $1245,1289$ 的括号严格正。它们都与主元 $367(10)$ 不相交。分母 $3456$ 使用 $1279$ 子式，结论见 `rowSource_denominator_pos`。这里用到了 [Bracket](../output/lean/Boundary/Bracket.lean) 的 Cauchy–Binet 正项下界与 [Witness](../output/lean/Boundary/Witness.lean) 的精确子式公式。

`corner_mem_strict` 和 `corner_zero` 给出四个开口同时为零的具体点，取 $a=x=(1,1,1,1)$、$b=(4,3,2,1)$。变换保号的反向定理为 `param_opening_nonneg_iff`、`param_opening_pos_iff`、`param_opening_zero_iff`。

## 实际像的条件

本节说明 [RowOrthant.lean](../output/lean/Boundary/RowOrthant.lean) 的待编译目标。`rowSource_physical_iff` 量化所有正 $Z$。给定任意严格核心和非负开口，邻域内分母保持严格正。在这个邻域里，$\mathrm{rowSource}(v)Z$ 的行空间属于实际振幅体像当且仅当四个开口坐标非负。这里还没有对外部数据换基。

`rowSource_image_iff` 要求 $Z$ 正且前八行为单位阵，基点 $u$ 属于严格核心开域并有四个非负开口。对它的某个十六维邻域内的每个 $v$，下述两个命题等价。

* 存在满秩非负源标架 $C$ 使 $CZ$ 的行空间等于在图中由 $\mathrm{rowSource}(v)Z$ 表示的点。
* $v$ 的四个开口坐标都非负。

`rowSpace_image_iff` 在任一括号非零时，把行空间等式与可逆左乘的等式互换。[Factor](../output/lean/Boundary/Factor.lean) 的物理括号判据排除了所有可能来自其它非负标架的负开口。这里的邻域位于行参数空间。把它映到真实 Grassmann 空间的欧氏开集，另需 [RowFamily](../output/lean/Boundary/RowFamily.lean) 中的图可逆性。

识别实际四层分量还需边界的复闭包和相对内点。此处未使用正规性或形式留数。

**English.** Dividing the four rows by the positive pivots on labels $3,6,7,10$ gives a frame with four independent entries per row. Each signed opening has the sign of a single free entry. The pivot minor is one and supplies a strictly positive term for both auxiliary brackets $1245$ and $1289$. A separate $1279$ minor certifies the denominator bracket $3456$. These tests ensure that the linear systems used by the inverse chart are nonsingular. The pending row-space lemma states that for every positive $Z$, on a neighborhood in the sixteen row coordinates the actual target point has a full-rank nonnegative source representative exactly when all four opening coordinates are nonnegative. The target chart and the recursive complex boundary are handled separately.

## 上游核对

2026-12-12 03:29 UTC 通过 Git 远端主分支指针核对以下版本，按项目索引及源码查找参数化与图表接口。仅直接引用本地锁定的 [Mathlib 31ce06ea](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Matrix/Mul.lean#L391) 的矩阵乘法、行列式、实数域和连续性结果。额外的 Cauchy–Binet 移植见 [Bracket 记录](Bracket.md)。

* [GDM PluckerChart](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerChart.lean) 为 Lean 4.36.0、Apache-2.0。其 `Matrix.pluckerNormalize` 对可逆主元块左乘逆，另有 GL 轨道中代表唯一性。这里主块本身就是对角矩阵，需要精确记录每个开口符号及逆解，直接用 `Matrix.diagonal_mul` 即可。
* [OpenAI CoordinateCharts](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/Grassmannian/CoordinateCharts.lean) 为 Lean 4.34.1、Apache-2.0。其 `chartQuotientMap` 和 `chartKernel` 表达商模图，未处理有序正子式及本题四个双向加列公式。
* [Anthropic formal-math](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md) 各工程单独锁版本，根目录为 Apache-2.0。所查目录和文件名未见本题的稀疏正标架反解。上述调查不证明其它工程中不存在等价结论。

## 核验

以下为资源允许时由主端在 `output/lean/` 使用的恢复命令。[参数审计](../draft/parameter/Audit.lean) 与[行空间审计](../draft/parameter/OrthantAudit.lean) 分开，以便单独复核已编译范围。

```sh
../../work/check lake build Boundary.RowPositive
../../work/check lake env lean ../../draft/parameter/Audit.lean
../../work/check lake build Boundary.RowOrthant
../../work/check lake env lean ../../draft/parameter/OrthantAudit.lean
```

2026-12-12 03:40 UTC 的单线程增量构建通过 `Boundary.Parameter`（200 行，4.6 秒）与 `Boundary.ParameterOpen`（113 行，7.9 秒）。时间取 Lake 的模块输出，未计排队。除模块系统兼容提示外，`openSource_eq_scale` 末尾的 `ring` 未执行，证明已由前一条 tactic 闭合。其余模块及传递公理暂未计入此批。

03:48 UTC 合并构建中通过了 `Boundary.RowPositive`（81 行，2.3 秒），所用 `Boundary.Bracket` 和 `Boundary.Witness` 均已编译。合并命令中的另一目标 `Boundary.Factor` 当时尚有两个局部错误。该次结果不包含 `RowOrthant`。

截至 03:52 UTC，`Parameter`、`ParameterOpen`、`RowPositive` 合计 394 行已通过锁定版 Lean 构建。独立编译暂停后，`RowOrthant` 92 行仅完成源码与接口核对。其依赖 `Factor` 和 `PivotTest` 的首次构建分别在连续性与更新下标、行空间改写处遇到错误，需待各自修复后再核。两个审计文件中的 `#print axioms` 尚未执行，后续结果以主端的 [STATE](STATE.md) 和实测输出为准。
