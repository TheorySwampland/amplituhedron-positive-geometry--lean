# 第四层实内点的十二维开片

**状态** 2026-12-12 03:52 UTC。以下为待编译的补强证明。此时个人编译已暂停，`SlicePatch` 103 行、`TwelvePatch` 88 行均只做了源码核对，尚未取得 Lean 构建及传递公理输出。主否证链可先从复维数和八维开片构造矛盾，再独立检验这里的实十二维片。

[自足稿 §2、§5](../input/four-wall.tex) 在同一实内点集中比较两种局部维数。这里处理正常的十二维开片。八维反常开片的构造采用另一张图，见[维数说明](Dimension.md)。两项均依赖真实的第四层分量及其指定实区域。

## 证明

沿用 [Window](../output/lean/Boundary/Flag.lean) 的实图 $f$、开参数区域 $D$ 和基点 $b$。置 $J=\{(0,3),(1,2),(2,3),(3,2)\}$，其坐标均在 $b$ 处为零。在开集

$$
U=\{y\in\operatorname{target}(f)\mid f^{-1}(y)\in D\}
$$

内，[窗口反解](../output/lean/Boundary/Flag.lean) 给出第四层实点必须满足 $f^{-1}(y)|_J=b|_J$。反向，凡是这四个坐标固定的参数，四个开口都非负且全为零。由 [真实边界链](../output/lean/Boundary/FourStep.lean) 的 `fourthPatch.contains`，参数对应点属于第四层指定实区域。因 $U$ 在环境中开，$U$ 中整个第四层实点集都属于该区域的相对内点。

删去 $J$ 的四个条目后还有十二个自由条目。将它们放回矩阵并恢复四个冻结条目得到连续映射 $r$。取 $V=r^{-1}(D)$，则 $V$ 在 $\mathbb R^{12}$ 中开，含有从 $b$ 删去冻结条目得到的向量。把 $f^{-1}$ 与删除条目的操作复合，并以 $f\circ r$ 为逆映射，即得第四层实内点与 $U$ 的交到 $V$ 的同胚。

* [SlicePatch](../output/lean/Boundary/SlicePatch.lean) 的 `Boundary.SlicePatch.exists_patch` 对任意有限冻结集、任意其余条目的枚举和任意部分同胚给出上述坐标证明。
* `Boundary.Orthant.local_face_iff` 对任意已选前缀描述真实目标邻域中的条件。将所选区域限制到母图后，逆坐标必须保持前缀开口冻结且所有开口非负，并且这两条也充分。前提为原始象限、该步的 `Follows` 及指定区域包含在所选分量的实点集中。
* [TwelvePatch](../output/lean/Boundary/TwelvePatch.lean) 的 `Boundary.Orthant.last_face_patch` 使用 `Orthant` 和 `Follows`。具体定理 `Boundary.FourStep.exists_twelve_patch` 假定 `Orthant W walls S` 和 `Chain W S`，并同时给出 $f(b)$ 在相对内点中以及包含它的真实开片的同胚。没有假定第四层实内点是流形。
* 这些命题自身不产生具体 $Z$、递归链或八维开片。要否定 A.1 的十二维流形要求，仅八维开片和第四层的复维数已足够。这里的同胚进一步检验同一相对内点还有十二维开片。

**English.** Within the open target neighborhood where the inverse returns to the parameter zone, the entire fourth real locus consists precisely of the points obtained by freezing the four opening entries. The actual induced region contains this locus there. Consequently the locus belongs to the relative interior. Deleting the four fixed entries in the inverse coordinates is a homeomorphism onto a nonempty open subset of real twelve-space, with inverse given by reinsertion followed by the forward chart. No manifold assumption on the fourth interior enters the construction.

## 接口和来源

按 [Parameter 上游记录](Parameter.md) 的相同提交核查。直接复用 [Mathlib 的部分同胚 API](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/OpenPartialHomeomorph/Basic.lean#L89) 和 [ContinuousOn.comp_continuous](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/ContinuousOn.lean#L538)。[GDM AffineRegularChart](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/RealAlgebraic/AffineRegularChart.lean) 从实射影概形的实解析化出发，[OrthantSubspaceIntersections](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Convex/OrthantSubspaceIntersections.lean) 计算线性子空间穿过的严格象限数。[OpenAI FieldAffineChartDimension](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Smooth/FieldAffineChartDimension.lean) 需要给定相对光滑维数。这里使用已建立的部分同胚和实点的冻结条件即可，未移植这些代码。

[审计入口](../draft/parameter/PatchAudit.lean) 列出相关声明。实际核验状态随构建另记。

## 后续核验

2026-12-12 05:06 UTC，两份开片模块均已编过。[ActualTrace](../output/lean/Boundary/ActualTrace.lean) 与 [审计输出](../output/lean/audit/Trace.txt) 进一步核实，无需预设前三层构成正几何就能比较同一实内点集的两块开片。`Orthant.with_closure` 证明在窗口内对上界取原始像的闭包仍是同一局部象限，原始区域本身始终由所有非负标架的行空间像给出。闭包只用于传递排除条件。第四括号严格负的反射点甚至在该闭包外。各个 `S₁` 至 `S₄` 的定义完全沿用原输入，未用闭包替换起点。选取四个代数分量另见 [Selection](../output/lean/Boundary/Selection.lean)。
