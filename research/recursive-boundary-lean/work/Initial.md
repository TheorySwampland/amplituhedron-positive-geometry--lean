# 所有正外部矩阵的初始对

## 结论与逻辑位置

[every_initial](../output/projection/audit/Initial.txt#L416-L425) 证明，对全部 $k\ge1,\ n\ge k+4$ 及有序最大子式为正的任意外部矩阵，初始复 Grassmannian 满足标准图正规性，且初始对通过[未定向区域检验](../output/lean/Boundary/ProjectiveA1.lean)。[initial_subspaces](../output/projection/audit/Initial.txt#L403-L415) 用 [Mathlib 子模表述](Grassmannian.md)进一步给出同维非空实开片、实内点生成整个复簇，以及完整未定向递归与图册递归的等价。

这一正向定理没有非空泛性或一般位置前提。[unsigned_iff_atlases](../output/projection/audit/Initial.txt#L426-L428)把[一般继承结论](Recursion.md)用到所有尺寸的原始量词中。否证处于递归要求。初始检验不含定向、唯一规范形式或留数。后代的失败仍只使用固定尺寸上的[正开族](Witness.md)。

## 数学对应

1. [Interior](../output/projection/Projection/Grass/Interior.lean) 用高斯平滑矩阵的前 $k$ 行得到严格源。取 $LZ=I_{k+4}$，对任一严格源 $C$，邻近目标标架 $Y$ 可提升为 $C+(Y-CZ)L$。它在邻域内保持严格正，并恰好映到 $Y$。满标架到子空间的商映射是开映射，因此严格源的像属于相对内点。高斯平滑将任意非负满秩源逼近为严格源，像的闭性给出内点闭包等式。
2. [Chart](../output/projection/Projection/Grass/Chart.lean) 任意指定一个无重复的枢轴元组，用有限置换补齐其余四个位置。将 $[I_k\mid y]$ 按照这个次序放入标架。枢轴子式为 $1$，逐列替换的子式等于对应的 $y_{ij}$。任一枢轴子式非零的满秩标架都由此得到，差一个可逆左因子。重复标号的子式恒零。
3. [Ring](../output/projection/Projection/Grass/Ring.lean) 在每个非空仿射图上，将所有归一化坐标代入上述子式，得到复多项式环到 $\mathbb C[y_{ij}]$ 的满射。满性由单列替换给出，核恰为图内消失理想。由商环同构，所有非空标准图坐标环均为整闭整环。[Real](../output/projection/Projection/Grass/Real.lean) 证明实图为开嵌入并覆盖全部实部，给任意相对内点集提供正确维数的拓扑图册。
4. [Affine](../output/projection/Projection/Grass/Affine.lean) 使用普通复点和多项式主开集构造仿射 Zariski 空间。借助零点定理将不可约闭点集的偏序和素理想偏序的反序同构，从而求出仿射点空间的 Krull 维数。[Dimension](../output/projection/Projection/Grass/Dimension.lean) 确认图参数化是复 Zariski 开嵌入。任一不可约闭集 $W$ 至少遇到一张图，所有包含 $W$ 的不可约闭集也遇到这张图。由 Mathlib 的余高度比较得全局上界 $4k$。任一张图的嵌入给出下界。审计[显式列出拓扑参数](../output/projection/audit/Initial.txt#L46-L76)。
5. [Irreducible](../output/projection/Projection/Grass/Irreducible.lean) 将全体复满秩标架视为不可约仿射空间的非空开集，证明其射影子式映射 Zariski 连续且像恰为整个复 Grassmannian。[Dense](../output/projection/Projection/Grass/Dense.lean) 在遇到一个非空实开集的图中，将齐次方程限制为复多项式，先沿实直线延拓，再以各坐标实轴无限推出该多项式恒为零。复不可约性把结论从一张非空复开图推广到整个簇。
6. [Initial](../output/projection/Projection/Grass/Initial.lean) 合并上述结果。真实起始对的所有未定向字段均直接得到，含闭性、符号与实部上的全图册。对每一递归后代，图册以外的区域字段由[一般传递定理](Recursion.md)保证。

## 复用核对

* 上述证明直接用 [Tau Ceti 满标架开商映射](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Grassmannian/Basic.lean#L273-L279)、[GDM 高斯矩阵](../output/lean/PaperLib/Analysis/ExpPolynomial/Gaussian.lean)与此前已有的[高斯逼近](../output/lean/Boundary/Smoothing.lean)。仿射图中主开集的延拓调用[基于 OpenAI 齐次化的通用引理](../output/projection/Projection/Normal/Chart.lean)，无需第四层不正规性结论。
* 复查了 [GDM 0909.0361 的图坐标工作](https://github.com/google-deepmind/formal-papers-2009/blob/718bb5295683880848fc51030af551ba21656ee4/arxiv/0909.0361/Papers/arxiv_0909_0361/GrassmannianPluckerAtlas.lean#L21-L48)。其目标是 $\mathrm{SL}_n$ 上的 Poisson 图坐标及代数粘合，枢轴取递增嵌入。此处要比较任意顺序的枢轴，兼顾普通实点和 Zariski 复点，并使用标准图消失理想。这里只读比对，未移植其源码。用 [Mathlib 的有限置换延拓](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Logic/Equiv/Fintype.lean#L156-L166)、[开嵌入的余高度](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/KrullDimension.lean#L73-L81)、[零点定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Nullstellensatz.lean#L171-L189)和[多项式环维数](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L119-L134)完成。没有新增外部包。

**English.** The starting pair satisfies the full unsigned initial-region test, and its complex Grassmannian satisfies the standard-chart normality predicate, for every admissible size and every positive external matrix. The nonempty real interior has the expected charts and generates the entire complex Grassmannian. Each standard nonempty chart ring is a polynomial ring in $4k$ variables. The dimension computation uses chains of irreducible closed sets in the homogeneous Zariski topology. Consequently the unsigned region recursion and the atlas-only recursion are equivalent in all sizes. These initial properties are consistent with failure of the recursive requirements.
