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

2026-12-12 UTC 查到 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam) 的 `main` 指向 `6fbdced1be1cb1154052f19f5ca64052e32dc819`。使用 [KuhnParity.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam/KuhnParity.lean#L664-L674) 中无附加数学假设的 `no_antipodal_map_sphere_succ`。输入是连续映射及其对二元群作用的等变性。所需三个来源模块及上游删取范围、原始文件校验和见 [ORIGIN](../output/lean/PaperLib/Topology/BorsukUlam/ORIGIN)，随附 [Apache-2.0](../output/lean/PaperLib/LICENSE)。

* 将符号、球面、坐标嵌入和极点定义合并为一个小模块。保留球面标号与 Kuhn 奇偶性证明。上游 [InvarianceDomain](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam/InvarianceDomain.lean#L657-L668) 还通过 Tucker 立方体与同伦证明区域不变性。小球限制直接使用上述奇映射障碍，可省去这些依赖以及 TauCeti 作用比较。保留的三份源码共 1,768 行，另有本地证明 158 行。
* OpenAI [open_eqdim](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/GeometricTopology/InvarianceOfDomain/Embeddings.lean#L95-L108) 对实有限维赋范空间要求两端维数相等、映射在开集上连续且单射，可以通过补零使用。上游 Lean 4.34.1，证明依赖其增广奇异同调。另有 [HamSandwich](https://github.com/akopjan/HamSandwich/blob/76202dbbb6610ffcebbccfbf7a56f833a4c2a376/HamSandwich/SphereOddDegree/BorsukUlam.lean#L135-L147) 对正维球面给出反足点取同值定理，依赖奇映射度数和同调，使用 Lean 4.28.0。两者均为 Apache-2.0，此处只核对源码，无需导入。
* 在 Anthropic [formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 的公开文件树按题名和模块名检索，没有发现单列 Borsuk–Ulam 或维数不变性的模块。此记录只涉及所查版本。

## 核验

Lean 4.37.0-rc1，Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`，使用本机缓存与共享队列。在 `output/lean/` 可单独运行以下命令。

```sh
../../work/check lake build Boundary.LocalDimension
../../work/check lake env lean ../../draft/dimension/Audit.lean
```

2026-12-12 03:16 UTC 构建通过三份 PaperLib 模块，分别用时 3.1、5.3、9.1 秒。原始证明中两处 `continuous_subtype_val` 在本版本有弃用警告。03:18 UTC 编译通过 `Boundary.Dimension`，用时 8.8 秒。03:20 UTC 的合并构建中，`Boundary.LocalDimension` 成功，用时 1.7 秒，有一条模块系统兼容提示。同一批次另有其它模块失败，不能由此推断整个工程已通过。上述耗时来自 Lake 的模块输出，不含排队时间。最终声明与传递公理由单元集中核验。
