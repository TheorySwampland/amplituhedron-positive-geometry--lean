# Physical bracket

[锁版工程](../output/lean/) 已构建 Stack、CauchyBinet、Shuffle、Bracket。最近一次核验范围见 [STATE](STATE.md)。下文将已通过的四个模块与 Factor 的续接点分开列出。

## Statement

[四墙稿 §2](../input/four-wall.tex) 的式 `eq:cb` 与 [主证明 §1](../input/attempt/proof.md) 中的半空间约束由本单元以下声明处理。

* [Stack](../output/lean/Boundary/Stack.lean) 定义 `bracket Y Z I` 为按顺序竖接两组四行的八阶行列式。更换前四行标架时，`bracket_mul_left` 给出共同乘因子。代数恒等式允许秩退化。
* [Shuffle](../output/lean/Boundary/Shuffle.lean) 的 `det_joinRows_pos` 将正矩阵的有序八阶子式推广到先列任意有序四元组 $T$、再列与其不交的有序相邻双对 $I$ 的顺序。证明按每个 $T$ 元素把相应逆序对成对消去。`TwoPairs` 要求有序且两对各自相邻，覆盖稿中的四个分子和分母，不含首尾绕回的相邻对。
* [Bracket](../output/lean/Boundary/Bracket.lean) 以 $A=[C;1_I]$ 和 $Z$ 为长方形因子，其中 $1_I$ 是单位矩阵抽出的四行。`bracket_expansion` 按八元子集 $s$ 对 $ZA$ 的主子式求和。`wallTerm_omit` 排除漏掉外部行的项。`wallTerm_join` 对余项在两边同时重排为 $T,I$，以分块上三角等式将源因子还原为 $\Delta_T(C)$。`bracket_nonneg` 给出任意 $10\times8$ 正数据与任意 $4\times10$ 有序四阶子式全非负的源矩阵的括号非负。`bracket_pos` 只需一个严格正的相离子式。
* `bracket_lower_bound` 保留该项的定量下界。`bracket_eq_zero_iff` 把正外部数据下的零点判定化为全部相离源子式均零。`bracket_eq_zero_of_support` 仅假定存在某一行支撑在外部四个标签之内，适用于有符号的数据。
* `bracket_mul_nonneg` 对任意左乘矩阵 $U$ 给出 $[U(CZ);Z_I][U(CZ);Z_J]\ge 0$，要求 $I,J$ 各自为两个相邻对。`bracket_div_nonneg` 在第二个括号非零时给出它们的比值非负。即使不知道 $U$ 的定向，也能排除符号相反的两个括号。

These results apply to all positive ordered maximal minors of the external data, with no genericity assumption. They give the necessary halfspace inequalities and a strict witness criterion. They do not establish the existence of an open orthant in the image, the choice of recursive components, the lower-dimensional relative interior, or a contradiction to the manifold axiom on their own.

## Dependency

* 截至 2026-12-12 03:19 UTC，核对 GitHub 默认分支的提交号与本机公开目录。直接复用 [OpenAI 的 Cauchy–Binet 文件](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/SpanningForest/CauchyBinet.lean#L3-L43)中前三个定理，见 [移植](../output/lean/Boundary/CauchyBinet.lean) 与 [许可证](../output/lean/license/OpenAI-LICENSE)。上游文件 SHA-256 为 `d9dc11fb28e2f9ecfea8cad79ca439ab58b09e03c499659a00905304f048467a`。原工程采用 Lean 4.34.1 和 Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`，Lean 源码适用 Apache-2.0。节选保留原命名空间、前提与证明，缩窄导入至 Mathlib 的特征多项式系数和 Schur 补模块，在本单元采用 Lean 4.37.0-rc1 和 Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。主子式形式要求交换环、有限且有可判定等号的两个下标类型，不要求可逆性。未导入上游挑战或答案模块。
* 另核对 [GDM PaperLib 的有限 Cauchy–Binet](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Determinant/CauchyBinet.lean#L662-L674)及[其分析版](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Matrix/CauchyBinetMinors.lean)，Lean 4.36.0，Apache-2.0。这些文件另需 TauCeti 和 PaperLib 模块。[TauCeti 的 Plücker 版本](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/ExteriorPower/Plucker.lean#L240)需要若干外部行列式、子模和 Plücker 工具。OpenAI 版本直接提供所需的按主子式求和形式，减少额外依赖。另查 [Anthropic](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md) 的项目目录、[Grinberg 项目的独立实现](https://faabian.github.io/algebraic-combinatorics/blueprint/sect0037.html)及 [Marín 的另一实现](https://github.com/karlesmarin/formalizations)，未从这些项目移植代码。

## Wall coordinate

[Factor](../output/lean/Boundary/Factor.lean) 与 [Witness](../output/lean/Boundary/Witness.lean) 对接，使用同一源框架和原稿相邻加列顺序。以 $t$ 表示允许正负的实开口参数，用 $t[i\mapsto1]$ 表示仅将第 $i$ 项改为 1。令 $B_i(t)=[C(t)Z;Z_{I_i}]$。`bracket_openSource_factor` 的目标为

$$
B_i(t)=t_i B_i(t[i\mapsto1]).
$$

* 第 $i$ 个接收列记为 $d_i$。在 $I_i$ 外，只有 $d_i$ 处的列会随 $t_i$ 改变。保留此前的正向加列时，原稿第二与第四次操作可能各改变两行。
* 沿第 $i$ 行展开相离的源子式。非零项必须取到 $d_i$，其中该行系数含因子 $t_i$。删去这一列后余子式与 $t_i$ 无关。故逐项抽出 $t_i$，不需要计算商的导数，也不用假设 $t_i$ 为正。
* 当核心严格且 $t$ 非负时，`bracket_openSource_denominator` 和 `bracket_openSource_coeff_pos` 分别用相离源子式证明分母与系数严格正。`eventually_bracket_openSource` 将这五个严格不等式保持到一般连续实扰动的邻域，允许开口穿过零点。结合 `bracket_mul_nonneg`，`openSource_image_iff` 在五个严格符号成立处给出存在某个非负源标架、其像与指定标架相差可逆左乘的充要条件。`eventually_openSource_image_iff` 进一步把严格符号除去，对任一正矩阵、严格核心与非负开口，允许十二个核心参数及四个开口作任意连续扰动，得到像的原像局部恰为非负正交象限。还需[目标图的局部逆](Inverse.md)才能得到整个目标邻域的正交象限。

**English.** The additional module targets the following argument. On every disjoint source minor, Laplace expansion in the active row leaves at most the destination column. Deleting that column removes all dependence on the selected opening. This proves the signed factorization before restricting to the nonnegative orthant. Positivity at unit opening persists by continuity. A change of basis preserves the product sign of the two brackets, excluding the negative side for every preimage. A local inverse in the target coordinates is needed independently.

[OpenAI 的秩一行列式引理](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/BernoulliCone/RankOneDeterminant.lean)讨论实赋范空间中的秩一线性算子。这一步直接用锁版 Mathlib 的 [Matrix.det_succ_row](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L798-L809)，能覆盖退化子式并精确保留接收列编号。

## Verification

* 2026-12-12 03:43 UTC，本仓提交 `ecf473b` 的四个模块通过 Lean 4.37.0-rc1 增量构建。Stack、Shuffle、Bracket 共 421 行，CauchyBinet 为 56 行移植文件。最后一次 Bracket 构建复用 Stack 和 CauchyBinet 的编译结果，Shuffle 耗时 6.8 秒，Bracket 耗时 2.9 秒。行数含注释及空行，时间不含等待锁。具体八阶行列式只通过等式改写，排列的正号由 `Equiv.Perm.sign_eq_prod_prod_Ioi` 逐项证明。
* 03:48 UTC 首次试编 Factor（39 秒）在 `at_destination` 的向量更新下标和 `continuousAt_bracket_openSource` 的复合函数推断处失败。03:49 UTC 已改用接收列统一系数公式、`Function.update_self` 和显式 `ContinuousAt.comp'`。停下个人编译时，改后 285 行仍未重验。若后续主端已核验，以 [STATE](STATE.md) 与集中核验记录为准。恢复核验时依当时的资源安排，在 `output/lean/` 使用 `../../work/check lake build Boundary.Factor`，待成功后用 `../../work/check lake env lean ../../draft/bracket/Audit.lean`。
* [Kernel](../output/lean/audit/Kernel.lean) 已含 Bracket 及所需上游定理的类型与传递公理检查。[单独审计入口](../draft/bracket/Audit.lean) 另含 Factor。在本记录撰写时，后者尚未运行。完整题面的 Comparator 状态与这些局部结果分开。
