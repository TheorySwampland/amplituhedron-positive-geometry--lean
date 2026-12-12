# 严格正核心和退化标架

本节对照[自足稿第 2、4 节](../input/four-wall.tex)和[实内点稿第 2 节](../input/attempt/work/real-interior.md)。正文用从一开始的标号引用四道墙、外部行和源子式，下列向量下标按 Lean 从零开始。[源矩阵](../output/lean/Boundary/Source.lean)使用 `Boundary` 命名空间。退化路径属于 `Boundary.Reach`。

## 源子式

`StrictCore a b x` 要求十二个分量全正，且对所有 $i<j$ 有 $b_i a_j-a_i b_j>0$。这与原稿的正比值严格递减等价。

* [Sparse](../output/lean/Boundary/Sparse.lean) 先用四阶行列式按首行展开，给出六列核心的全部十五个有序最大子式的符号。这里十五种情况是列集合的分类，参数是自由实数。`sparse_minor` 把任意四列子式写成正权重之积乘以压缩后的核心子式。若选到同一叶的两列，`sparse_minor_zero` 给出零。其余情形由 `sparse_minor_pos` 得严格正。
* [Adjacent](../output/lean/Boundary/Adjacent.lean) 的 `addColumn_minor` 在任意实 $k\times n$ 矩阵中处理接收列。当有序列集 $T$ 中第 $i$ 个位置是接收列 $d$ 时，加入 $r$ 倍源列 $s$ 后的子式恰为 $\Delta_T+r\Delta_{T[i\mapsto s]}$。若 $s,d$ 相邻，替换后的列表仍弱递增，有重复时其子式为零。`minor_le_addColumn` 因而表明在 $r\ge 0$ 时所有有序最大子式都不减，假设仅为原矩阵全部有序最大子式非负。`SourceFrame.addColumn` 同时保留严格正的秩见证。
* [Witness](../output/lean/Boundary/Witness.lean) 按稿中顺序做四次操作。对所有非负开口参数，`openSource_sourceFrame` 给出非负且满秩的标架。`openSource_support` 在 $t_i=0$ 时保证该行只落在中心与所选叶上。`openSource_denom` 与 `openSource_witness` 对任意实开口给出下表恒等式，包含其它开口同时非零的情况。

| 原稿列集 | 开口后的子式 |
| --- | --- |
| $1279$ | $b_0 a_1-a_0 b_1$ |
| $5679$ | $t_0 x_0 x_1$ |
| $3479$ | $t_1$ |
| $359(10)$ | $t_2 x_2 x_3$ |
| $3578$ | $t_3$ |

## 中心极限

以下为书面推导和 Lean 源码的对应说明。首次检查在 `exists_strict_path` 的两处重写失败。两处已按日志修订，尚未重核，后续两个模块尚未编译。

[CoreLimit](../output/lean/Boundary/CoreLimit.lean) 直接选择变化的四行标架，避免另证正核心在正交补下的逼近性质。设 $W$ 的四列为 $w_i\in\mathbb R^2$，所有 $\delta_{ij}=\det[w_i,w_j]$ 在 $i<j$ 时均严格正。设

$$
A=(\delta_{12},\delta_{02},\delta_{01},0),\qquad
B=(0,\delta_{23},\delta_{13},\delta_{12}),\qquad
u=A+B,\quad v=2A+B.
$$

对 $\varepsilon>0$，取原严格核心参数 $a=u/\varepsilon,b=v/\varepsilon$。有 $v_i u_j-u_i v_j=A_i B_j-B_i A_j$，其中唯一需化简差式的情形用 $\delta_{02}\delta_{13}-\delta_{01}\delta_{23}=\delta_{03}\delta_{12}$。由三列线性关系，$W\operatorname{diag}(1,-1,1,-1)$ 同时消去 $u,v$。于是左乘前两行为 $\varepsilon e_0,\varepsilon e_1$、后两行为 $W$ 的矩阵，恰得 `sourcePath`。该四行换基矩阵的行列式为 $\varepsilon^2\delta_{23}>0$。源标架的变换后表达式对 $\varepsilon$ 仿射，极限保留两个独立中心方向和所需的两行叶组合。

在外部矩阵的首八行所定基底中，`centerFrame D` 是显式标架 $\begin{pmatrix}I_2&0\\0&D\end{pmatrix}$，此处 $D$ 按列存放。终点和此标架相差固定的左下分块三角基变换，其行列式为 $v_0u_1-u_0v_1>0$。左乘其逆得到实际标架的连续路径。`LeadingBasis.exists_strict_path` 允许固定任意实第四开口，其源矩阵的非负性另要求开口非负。

[ReachLimit](../output/lean/Boundary/ReachLimit.lean) 区分两个输入。在 [Reach](Reach.md) 的正开口分解中第四比固定为一，得到 `thirdFrames` 的闭包。在零开口分解中允许第四比任意严格正，得到 `fourthFrames` 的闭包。右乘首八行矩阵可恢复原始外部数据。[CenterChart](../output/lean/Boundary/CenterChart.lean) 使用主元列 $1,2,7,8$。终点主元行列式为 $\det[D_4,D_5]$，取非零主元邻域后，图映射连续，闭包结论传入同一十六维仿射图。

| 声明 | 输入 | 输出及用途 |
| --- | --- | --- |
| `LeadingBasis.center_mem_closure` | 外部矩阵的首八行是单位阵，叶比及有序二阶权子式严格正，固定第四开口 | 实际四行标架处于固定叶和固定开口族的欧氏闭包 |
| `centerFrame_mem_closure`、`centerFrame_mul_mem_closure` | 正外部矩阵及 `Reachable` | 正规化与原始基底中的三墙族极限，第四开口严格正 |
| `centerFrame_mem_closed_closure`、`centerFrame_mul_mem_closed_closure` | 正外部矩阵及 `ClosedReachable` | 两种基底中的四墙族极限，第四开口为零 |
| `OpenData.mem_thirdChart_closure` | 正外部矩阵及 `OpenData Z g` | 对应 $D_0$ 的八参数图，供第三层的反射排除论证使用 |
| `ClosedData.mem_fourthChart_closure` | 正外部矩阵及 `ClosedData Z g` | 对应 $D_1$ 的八参数图，供第四层的多项式延拓使用 |

两种图闭包仅用到前一组输入的正开口分解以及后一组输入的零开口分解。限制到主元非零邻域之后才用图映射的连续性。反射排除与复代数延拓另见 [Reflection](Reflection.md) 和 [Dimension](Dimension.md)。

**English statement.** For a rectangular real matrix with all ordered maximal minors nonnegative, each such minor increases weakly under a nonnegative addition between adjacent columns. In the four-wall family each of the four witness minors equals the corresponding opening times its displayed positive coefficient, with no restriction on the other openings. The two circuits on triples of leaf columns yield a continuous degeneration through positive cores, keeping leaf ratios and the fourth opening fixed. Its endpoint is the chosen two-plane lifted with the central pair. The positive-opening and zero-opening families yield distinct closure statements. Proving that the images belong to the selected recursive components and that the first limit is a Euclidean boundary point requires separate arguments.

## 依赖

* 直接使用 [Mathlib 行列式库](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean)的 `det_mul_row`、`det_zero_of_column_eq`、`det_updateCol_add`、`det_updateCol_smul`、`det_succ_row_zero`、`det_fin_three`，以及[矩阵拓扑](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Instances/Matrix.lean)。前述行列式恒等式适用于交换环，本单元取实数。版本为 Lean 4.37.0-rc1 和 Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`，Mathlib 许可为 Apache-2.0。
* 2026-12-12 03:21 UTC 查 GitHub 默认分支及本机源码索引。[GDM PaperLib 的相邻初等矩阵](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Matrix/TotallyNonneg/Basic.lean#L148-L228)可证明变换矩阵各阶子式非负，但其 `IsTotallyNonneg.mul_of_ordered` 要求两个方阵都满足全阶子式非负。当前矩形源具有负元素，只有有序最大子式保证非负。直接用 Mathlib 逐列多线性还可保留每个子式的精确增量。PaperLib 的[正交补对偶](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Grassmannian/PluckerDuality.lean)依赖多个 PaperLib 与 TauCeti 模块，[TauCeti 的 Plücker 恒等式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/ExteriorPower/Plucker.lean)给一般外幂坐标。这里直接用二行的两条三项线性关系和二阶 Plücker 恒等式，保留实际标架、正行列式和固定开口。另查 [OpenAI](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI) 与 [Anthropic](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 的公开索引，未发现该具体稀疏图的适配实现。此处没有直接摘取这些仓库的源码。

另核对上游工具链、清单和许可。PaperLib 的 [Lean 4.36.0 清单](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/lake-manifest.json) 锁 Mathlib `fc4f59e5`，TauCeti 的 [Lean 4.37.0-rc1 清单](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/lake-manifest.json) 锁不同的 Mathlib `9a422c5b`，OpenAI 的 [Lean 4.34.1 清单](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/lake-manifest.json) 锁 `d13f23b7`。Anthropic 的各工程独立锁版本。上述四仓的相应 Lean 源码许可均为 Apache-2.0。没有移植的声明未在这里单独重放。

## 核验

截至 2026-12-12 03:53 UTC，此处经单线程共享队列完成四个模块，共 362 行新增 Lean。所列成功耗时为该模块通过的一次编译，不含之前的失败、排队、其它模块或共享账号消耗。

| 模块 | 行数 | 范围 |
| --- | ---: | --- |
| `Boundary.Source` | 53 | 已构建，5.9 秒 |
| `Boundary.Adjacent` | 99 | 已构建，2.8 秒 |
| `Boundary.Sparse` | 120 | 已构建，13 秒 |
| `Boundary.Witness` | 90 | 已构建，8.5 秒 |
| `Boundary.CoreLimit` | 232 | 首次编译 28 秒，失败后修订，待重核 |
| `Boundary.ReachLimit` | 142 | 已写，待编译 |
| `Boundary.CenterChart` | 123 | 已写，待编译 |

[首轮编译摘录](../draft/source/Build.txt)保留模块名、计时与失败位置。`CoreLimit` 首次编译只报 `LeadingBasis.exists_strict_path` 原第 211、217 行的重写错误。Lean 未先化简刚构造的匿名函数应用，现以 `change` 显式写出矩阵等式再重写。新指示生效后停止单独排队，这里的三个后续模块共 497 行均未获通过记录。类型及传递公理检查入口见[源矩阵审计](../draft/source/Audit.lean)与[极限审计](../draft/source/LimitAudit.lean)，本分支未单独运行，集中结果以[单元核验状态](STATE.md)为准。

**Verification scope.** The four source-matrix modules built successfully. The core-degeneration module was edited after a failed build. The three limit and chart modules await verification. No claim of verification of the full recursive obstruction or of the original Comparator question follows from these module builds.

以下为主端在 `output/lean/` 复查所用的独立命令示例，依赖模块预先就绪，按当期资源安排执行。前两条用于极限源码，后两条用于审计。

```sh
../../work/check lake build Boundary.ReachLimit
../../work/check lake build Boundary.CenterChart
../../work/check lake env lean ../../draft/source/Audit.lean
../../work/check lake env lean ../../draft/source/LimitAudit.lean
```

另有[端点标架草稿](../draft/source/Direct.lean)，直接计算极限源的 $1279$ 子式为 $\delta_{12}\delta_{23}^2$，并以连续极限处理其它子式的非负性，另列严格交叉积与比值的等价。此草稿未编译，主链不依赖它。
