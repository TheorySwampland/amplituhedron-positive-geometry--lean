# 第三层的排除侧

[自足稿 §4，尤见 347–370 行](../input/four-wall.tex#L347-L370) 与 [10884f6 的实内点稿 §2](../input/attempt/work/real-interior.md#L29-L63) 取两条符号相反的实弧。这里用同一图中的一次反射，从任意趋近的严格第三层点构造相反一侧。论证对每个归一化正外部矩阵成立，不需要另选弧的补基。

## 坐标

在[主元图](Basis.md)中把四列主元排成 $1,2,7,8$，其余列为 $3,4,5,6$。设图标架经此重排为 $[I_4\mid y]$。对第一个环境坐标取相反数后，再用反射矩阵 $R=\operatorname{diag}(-1,1,1,1)$ 恢复单位主元，就得到 $[I_4\mid Ry]$。这个实连续自映射固定所有包含中心二平面的点。

若下方标架按同样顺序为 $[P\mid F]$，其第一行为第一坐标轴，则 $P$ 的第一行为 $e_1^{\mathsf T}$，$F$ 的第一行为零。记 $K=F-Py$。由 $e_1^{\mathsf T} K=-e_1^{\mathsf T}y$ 可得

$$
 F-P R y=(I_4-2(P e_1)e_1^{\mathsf T})K,\qquad
 \det(I_4-2(P e_1)e_1^{\mathsf T})=1-2e_1^{\mathsf T}P e_1=-1.
$$

这同时适用于物理墙的下方标架和每个逆映射线性系统。外部的第 9、10 行即使带有中心分量，公式仍然成立。

## 引理对应

* [Reflection.lean](../output/lean/Boundary/Reflection.lean) 的 `det_reflected_residual` 证明上述符号。每行参数 $u_i$ 的第一项改为 $u_{i1}-2(P(u))_{i1}$，其中 $P(u)$ 是变动标架的实际主元块。这一修正把主元块变成 $P(u)R$，保留自由块，且四个开口参数都不变。`Family.Good.reflected` 证明主元与行恢复系统仍可逆。`boundary_of_reflected` 只用相对拓扑和反射固定性。
* [Opposite.lean](../output/lean/Boundary/Opposite.lean) 的 `reflect_forward` 把上述修正用于归一化外部矩阵。`bracket_reflect` 和 `reflect_excluded` 分别给出物理墙括号的反号和对整个非负源像的排除。后者使用[同号展开](Bracket.md)及真实行空间的相等条件，因此已覆盖其它原像。`reflect_third` 保证反射仍在前三个开口为零、去掉符号约束的同一参数片中。
* `boundary_of_third` 需要第三层实区域 $S$ 闭且包含严格开口族 $T$，$S$ 仍在真实像中，第三层复分量的实点集包含上述无符号参数片。设 $p$ 为 $T$ 的中心极限点，则 $p\in S$。若它在第三层全实点集中是相对内点，连续反射会把某个邻近严格点反射到该内点邻域中。该反射点仍在同一实点集，却被正号排除，故 $p\in\partial S$。

最后一步没有假定 $p$ 为光滑点。第三层分量的选择、无符号参数延拓、核心退化开片、第四层的相对内点和维数冲突各有独立前提。本模块不使用 A.2 正规性或 P2 留数。

**English.** In the pivot chart, reflection of the first central coordinate fixes every plane containing the central pair. A rank-one determinant identity reverses the fourth bracket while preserving the nonvanishing conditions for rational recovery. Correcting the first coefficient in each row by twice its actual first entry realizes the reflection in the same unrestricted three-wall family. Consequently the reflection of a strictly opened point lies outside the entire nonnegative source image. Once the family is known to lie in the third component and the original points converge to the specified central locus, continuity proves that the limit belongs to the relative Euclidean boundary.

## 复用

直接调用锁定的 Mathlib [矩阵行列式引理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean#L414-L419) 和 [矩阵逆序乘积](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L654)，Lean 4.37.0-rc1，Mathlib [Apache-2.0 许可](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/LICENSE)。第一项适用于任意交换环上的秩一修正，第二项在实方阵上不要求预设可逆。通过 `Boundary.Factor` 间接使用 [OpenAI Cauchy–Binet 证明](Bracket.md#dependency)。

2026-12-12 UTC 在 [OpenAI 231fff3d](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean)、[GDM 6fbdced1](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819)、[Anthropic 6bb031d7](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 的公开路径索引与在线检索中未发现可直接调用的递归墙反射定理。[GDM 的 Plücker 图接口](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerChart.lean) 处理一般行归一化，与此处针对第一中心坐标、保留同一受限参数片的计算分工不同。本模块未独立移植第三方源码。结论只涉及此次检查范围。

[Comparator 引用的 YonedaAI 区间例](https://github.com/YonedaAI/math-qg-representation-library/blob/82a8e3c499d3fef0b470e928b143f082cd99aa1b/lean/QGRep/Topics/PositiveGeometries.lean) 给出端点留数与剖分恒等式，其高维递归边界对应尚未提供可复用的标架或拓扑接口。此处没有导入该文件。

## 检查范围

2026-12-12 03:51 UTC，锁定工程的一次增量构建报告 `Built Boundary.Reflection (5.0s)`。该模块净新增 137 行，SHA-256 为 `66ff749353303a00e20d167d6e98372b0f594d4f563b6123dfd47d0ed53673b2`，有模块导入与化简战术的提示。同期运行的 `CoreLimit` 有两个改写错误，整条构建命令返回失败。`Reflection` 自身已核验的是行列式反号、参数修正、可逆性和带外侧假设的相对边界推论。

依照暂停新排队的指令，截至 03:53 UTC 尚未核验 `Opposite` 的 157 行应用证明。它仍待 `Factor`、`RowFamily` 与相应图表依赖构建，再检查 [Defect.lean](../output/lean/Boundary/Defect.lean) 中 `Boundary.Pivot.true_boundary_near` 的实参匹配。上述关于 `Opposite` 的引理对应是源码目标。[已编模块的类型和公理审计脚本](../draft/reflection/Audit.lean)与[应用证明的审计脚本](../draft/reflection/OppositeAudit.lean)分开保存，实际公理检查记录以主端汇总为准。本记录本身没有声称审计已通过。
