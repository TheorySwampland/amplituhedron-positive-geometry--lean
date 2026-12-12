# 实内点维数障碍

[自足稿](../input/four-wall.tex)末节使用维数不变性。这里直接使用 Borsuk–Ulam 定理。给定一个模型维数为 $n$ 的流形开片，只要它有到 $\mathbb R^m$ 的连续单射，就有 $n\le m$。因此在本题中，只需证明八个连续坐标可以区分选定实开片上的点。无需假定坐标逆映射连续、可微或保定向。

## Lean 接口

* [Boundary.Dimension](../output/lean/Boundary/Dimension.lean) 的 `Boundary.no_injection_of_lt` 取任意自然数 $m<n$、非空开集 $V\subseteq\mathbb R^n$ 及一张定义在整个 $\mathbb R^n$ 且在 $V$ 上连续的映射 $f\colon\mathbb R^n\to\mathbb R^m$，得出 $f$ 在 $V$ 上不能是单射。`Boundary.no_injection_12_8` 固定 $n=12$、$m=8$。
* [Boundary.LocalDimension](../output/lean/Boundary/LocalDimension.lean) 的 `Boundary.chart_patch_contradiction` 取任意拓扑空间 $\alpha$ 和集合 $S\subseteq\alpha$，赋予 $S$ 子空间拓扑。假定 $S$ 有以 $\mathbb R^n$ 为模型的图册、$p\in S\cap U$、$U\subseteq\alpha$ 是开集、$g\colon\alpha\to\mathbb R^m$ 是连续函数且在 $S\cap U$ 上单射。当 $m<n$ 时推出矛盾。`Boundary.chart_patch_12_8` 取本题的两个维数。

相对内点的应用取 $S=\operatorname{int}_{F(\mathbb R)} S_F$。使用局部图时，$\alpha$ 可直接取图所在的环境空间。与 ABL 对照时，仍需从 P1 得到第四子对，证明分量维数和该子对的实区域，确认所选点属于其相对内点，并在整个 $S\cap U$ 上证明八个坐标能分离点。仅在某个八维子集上分离点没有这一推论。正规性、取留数的约定和外部数据的开性都没有进入这个维数引理。

## 证明对应

取图 $e$，将 $g\circ e^{-1}$ 限制在 $e$ 的目标开集内且逆像落入 $U$ 的点上。所得区域包含 $e(p)$。在其中任取小球，将单位球面 $S^m\subseteq\mathbb R^{m+1}$ 补零、缩放并平移到这个球内。若连续单射存在，则球面上得到连续单射 $a\colon S^m\to\mathbb R^m$。把 $a(y)-a(-y)$ 除以其非零范数，得到连续奇映射 $S^m\to S^{m-1}$，与 `no_antipodal_map_sphere_succ` 矛盾。Lean 中 `AntipodalSphere k` 的环境空间是 $\mathbb R^k$，球面维数为 $k-1$。自变量和因变量的指标因此分别是 $m+1$ 和 $m$。

**English.** A chart on the relative interior would transfer the separating projection on its open patch to a continuous injection from a nonempty open set in $\mathbb R^{12}$ into $\mathbb R^8$. Restriction to a small $8$-sphere, subtraction at opposite points and radial normalization would yield an odd map $S^8\to S^7$. The Borsuk–Ulam obstruction already applies to topological charts. The geometric argument must separately establish the recursive component and the relative openness of the patch.

## 上游来源

2026-12-12 UTC 查到 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam) 的 `main` 指向 `6fbdced1be1cb1154052f19f5ca64052e32dc819`。使用 [KuhnParity.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam/KuhnParity.lean#L664-L674) 中无附加数学假设的 `no_antipodal_map_sphere_succ`。输入是连续映射及其对二元群作用的等变性。本地三个模块取自六份上游源码。具体删取范围和原始文件校验和见 [ORIGIN](../output/lean/PaperLib/Topology/BorsukUlam/ORIGIN)，随附 [Apache-2.0](../output/lean/PaperLib/LICENSE)。

* 将符号、球面、坐标嵌入和极点定义合并为一个小模块。保留球面标号与 Kuhn 奇偶性证明。上游 [InvarianceDomain](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam/InvarianceDomain.lean#L657-L668) 还通过 Tucker 立方体与同伦证明区域不变性。小球限制直接使用上述奇映射障碍，可省去这些依赖以及 TauCeti 作用比较。保留的三份源码共 1,768 行，另有本地证明 158 行。
* OpenAI [open_eqdim](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/GeometricTopology/InvarianceOfDomain/Embeddings.lean#L95-L108) 对实有限维赋范空间要求两端维数相等、映射在开集上连续且单射，可以通过补零使用。上游 Lean 4.34.1，证明依赖其增广奇异同调。另有 [HamSandwich](https://github.com/akopjan/HamSandwich/blob/76202dbbb6610ffcebbccfbf7a56f833a4c2a376/HamSandwich/SphereOddDegree/BorsukUlam.lean#L135-L147) 对正维球面给出反足点取同值定理，依赖奇映射度数和同调，使用 Lean 4.28.0。两者均为 Apache-2.0，此处只核对源码，无需导入。
* 在 Anthropic [formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 的公开文件树按题名和模块名检索，没有发现单列 Borsuk–Ulam 或维数不变性的模块。此记录只涉及所查版本。

## 核验

Lean 4.37.0-rc1，Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`，使用本机缓存与共享队列。以下是 `output/lean/` 中的复现入口。共享机器上的编译与审计按当前协调安排执行。

```sh
../../work/check lake build Boundary.LocalDimension
../../work/check lake env lean ../../draft/dimension/Audit.lean
```

2026-12-12 03:16 UTC 构建通过三份 PaperLib 模块，分别用时 3.1、5.3、9.1 秒。原始证明中两处 `continuous_subtype_val` 在本版本有弃用警告。03:18 UTC 编译通过 `Boundary.Dimension`，用时 8.8 秒。03:20 UTC 的合并构建中，`Boundary.LocalDimension` 成功，用时 1.7 秒，有一条模块系统兼容提示。同一批次另有其它模块失败，不能由此推断整个工程已通过。上述耗时来自 Lake 的模块输出，不含排队时间。最终声明与传递公理由单元集中核验。

## 四墙图中的应用

截至 2026-12-12 03:51 UTC，坐标与延拓模块已过编译。下文中 `RowEquation`、`Separation` 和 `ChartData` 的内容为待核验的证明源码。按资源调整停止单独编译，已保留 [分离审计输入](../draft/dimension/Separation.lean) 与 [坐标审计输入](../draft/dimension/ChartData.lean)。核验状态以单元的后续集中核验记录为准。

取前八根外部向量作基，按原始标签 $1,2,7,8$ 固定四个主元列，按 $3,4,5,6$ 排列自由列。在这个图中，$y$ 有十六个实坐标，前两行 $X$ 是两个中心主元行在自由列上的值。后两行写成二分量列 $g_0,\dots,g_3$，补上 $e_1,e_2$ 成为六列矩阵 $E$。$X=0$ 恰是图中平面包含中心轴的条件。以下区分两个用途不同的参数开集。

* [Chart](../output/lean/Boundary/Chart.lean) 的 `bottomEight` 将后两行按行展开，`bottomEight_injOn_central` 证明这八个坐标可区分所有 $X=0$ 的点。[Central](../output/lean/Boundary/Central.lean) 中的 `centralEight` 给出该坐标子空间和 $\mathbb R^8$ 的同胚。`exists_eight_patch` 将同胚限制到任意与这个子空间局部相等的区域，在坐标两端实际给出非空开片。
* 先在**第四道墙关闭**时，设某个非空欧氏开集中的每个 $g$ 都有 $\operatorname{centralGraph}(g)\in Q(\mathbb R)$。`centralGraph_mem_of_eventually` 沿实线性嵌入 $g\mapsto (0,g)$ 限制定义 $Q$ 的每个复多项式。其值是实解析的复值函数，在开片上为零便在整个八维参数空间上为零。这里直接引用 Mathlib 的 [AnalyticOnNhd.eval_linearMap](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Analytic/Polynomial.lean#L79-L90) 和 [AnalyticOnNhd.eq_of_eventuallyEq](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Analytic/Uniqueness.lean#L232-L238)。结论只给出中心平面属于复簇的实点集。正区归属需另用真实边界。
* 对**第四道墙打开**的参考点 $p$，[RowEquation](../output/lean/Boundary/RowEquation.lean) 的 `eventually_central_of_rowEquations` 使用两个非零图分母与严格负的判别式。这些严格条件在邻域内保持。若每个附近的 $y\in Q(\mathbb R)$ 对两个上行分别满足四线系统的所有三阶子式为零，则 `Transversal.Valid.rigid` 迫使两行都为零。[ChartData](../output/lean/Boundary/ChartData.lean) 的 `OpenData.valid_referencePoint` 将此图判据与外部矩阵及固定平面参数对应起来。
* [Separation](../output/lean/Boundary/Separation.lean) 的 `mem_ri_induced_of_local_boundary` 直接处理 A.1。若在某点附近 $Q(\mathbb R)\subseteq\partial S$，则该点属于子区的相对内点。证明在 $Q(\mathbb R)$ 的子空间拓扑中先保留开邻域，再将内点嵌入闭包。`eventually_central_equalities` 对应 [real-interior.md 式 (1)](../input/attempt/work/real-interior.md)。在所列前提下，$Q(\mathbb R)$、所赋子区及其相对内点局部都等于 $X=0$ 的集合。
* `not_chart_of_central_patch` 直接排除相对内点上的高维图册。`not_required_of_rowEquations` 假定 $p\in Q(\mathbb R)$、图判据有效、秩约束在整片实点集上成立，且附近每个 $X=0$ 的点都属于父区的实际边界，由此排除子区的十二维必要条件。`parent_not_required_of_rowEquations` 还要求 $Q$ 通过实际分量检验，再用 P1 排除十三维父区条件。`fourth_patch_of_two_graphs` 以两片参数集的输入为基础，同时给出维数矛盾和相对内点的非空八维局部同胚。实际分量、输入开族和前几次递归需结合相应几何定理查验。

**English.** This is the mathematical correspondence for the proposed final step. The chart and continuation modules compiled. The integration of the two patches with A.1 still awaits verification as of 03:51 UTC. The pivot labels are $1,2,7,8$, and the free columns have labels $3,4,5,6$. The upper two free rows vanish precisely on the central locus. The lower rows identify it with $\mathbb R^8$. A real open set obtained with the fourth wall closed determines every complex polynomial on this linear locus. Consequently the second reference plane belongs to the real locus of the same complex component. At that plane, the fourth wall is open and the transversal discriminant is negative. The rank equations on the entire real locus force the upper rows to vanish locally. Inclusion of the nearby central locus in the actual parent boundary then survives the relative-interior and closure operations of A.1. These last two inclusions are distinct hypotheses in the local theorem.

### 核验范围

* 03:28 UTC，`Boundary.Chart` 增量构建成功，5.3 秒。03:39 UTC，`Boundary.Central` 增量构建成功，6.6 秒。两模块合计 278 行本地源码。后者有一条命名空间提示，内部 `Affine` 解析到预期的 `Boundary.Affine`。
* 尚未编译的三个衔接模块共 242 行。先核 `Boundary.RowEquation` 和 `Boundary.Separation`。后续 `Boundary.ChartData` 还依赖 `Boundary.OpenData`。源码本身不构成这些陈述的通过记录。
* [Localization.lean](../draft/dimension/Localization.lean) 是独立草稿。它将 `ri` 和 `induced` 对应到子空间内点与闭包，研究任意开嵌入限制后的拓扑条件，暂未编译。`no_ambient_chart_of_rowEquations` 直接针对欧氏模型上的整体实内点图册，其证明拟经 `atlas_of_euclidean` 和 `atlas_preimage` 转到上述局部坐标。即使该过渡成立，具体射影图、代数分量与维数的识别仍须各自核对。
