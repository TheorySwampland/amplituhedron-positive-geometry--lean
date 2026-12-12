# 从齐次边界到坐标图

[原题](../input/06-tree-amplituhedron-positive-geometry.md)的固定尺寸部分用实平面、复 Grassmann 簇和齐次方程。[仿射主证明](../output/lean/Boundary/Main.lean)在图中完成否证。这里解释两者的桥接。[第一轮射影审计](../output/lean/audit/Projective.txt)与[全局维数审计](../output/lean/audit/Global.txt)均已通过。最终的 [GlobalTest](../output/lean/Boundary/Global.lean) 直接使用整个复射影点空间的 Krull 维数。

## 平面与实点

[PivotTopology](../output/lean/Boundary/PivotTopology.lean) 把实四平面定义成八维实空间的四维子模。投影把满秩四行标架送到其行空间，平面空间赋商拓扑。分别取四个标准基向量作行，或用任一平面的有序基作行，可见空间有点且投影满射。对于任意可逆实基矩阵 $B$，图映射为
$$
x\longmapsto\operatorname{rowspan}([I_4\ x]_{1278}B).
$$
这是开嵌入。为检验其开性，拉回到标架空间，先右乘 $B^{-1}$，再检查枢轴子式非零及图矩阵属于所给开集。图矩阵仅需在枢轴非零处连续。`graphPoint_preimage_amplituhedron` 给出所有非负满秩源标架的像在此嵌入下的逆像。取 $B$ 为正数据的首八行，便与仿射计算完全一致。

[RealPoint](../output/lean/Boundary/RealPoint.lean) 的实比值判据允许任意非零主子式。设其列集有序标号为 $I$，矩阵块为 $U$。将复标架 $Y$ 左乘 $U^{-1}$ 后主块变为单位阵。把第 $i$ 个主列换成第 $j$ 列的子式就是新标架第 $(i,j)$ 个条目。由此全部 Plücker 比值为实时，得到一个实标架。没有以光滑性筛选实点。逆向直接把实子式映入复数。

[Localization](../output/lean/Boundary/Localization.lean) 给出 `ri_subtype` 和 `closure_ri_subtype`。它们把仿射相对邻域、环境闭包再取交的记法与子空间内点、子空间闭包逐字对应。`boundary_preimage` 和 `induced_preimage` 说明开放图中可先限制再取实际边界、内点与闭包。`regularRegion_preimage` 还限制拓扑图册，允许某张图上的实区域为空。`atlas_of_euclidean` 处理通常的欧氏范数与有限个实坐标的模型空间。

## 复闭包与分量

[PluckerTrace](../output/lean/Boundary/PluckerTrace.lean) 在任意列标号 $I:\{1,2,3,4\}\to\{1,\ldots,8\}$ 上记录子式。使用有重复和非递增的标号使单列替换公式无须重新排序。重复列给零，置换列只引入置换符号。齐次方程的系数在 $\mathbb C$。用主子式给仿射多项式齐次化，再乘一次主子式，即得到一条在所有图外标架上自动成立的齐次方程。反向在图上直接代入各子式的多项式。由此 `projective_affine_trace` 对任意实标架族给出射影复闭包在图中的精确限制。先取欧氏边界这一点在此定理中由输入族控制。

[ProjectiveComponent](../output/lean/Boundary/ProjectiveComponent.lean) 从一个仿射极小素理想 $Q$ 出发，取其零集经图嵌入后的齐次闭包。零点定理使原图内的消失理想恰为 $Q$。若它真包含在另一个不可约闭子集中，后者也遇到同一图。限制后的素理想介于实际边界理想与 $Q$ 之间，因极小性而相等。用主子式乘齐次方程，借不可约性消去该因子，得到两个全局闭集相等，矛盾。这个方向足以把 P1 的要求传回仿射图，且没有假设所有全局分量均遇到所选图。

[HomogeneousPoint](../output/lean/Boundary/HomogeneousPoint.lean) 在非零 Plücker 向量上以全部齐次消失方程编码射影点。`homogeneousAt_eq_iff` 证明这恰是模掉一个公共非零复数因子。由齐次主开集定义 Zariski 拓扑。`MaximalComponent.mem_components` 直接证明构造出的点集属于 Mathlib 的 `irreducibleComponents`。即便标架方程同时在秩不足的标架上成立，射影点的定义也从未纳入零向量。

[Spectrum](../output/lean/Boundary/Spectrum.lean) 独立核对仿射约定。`coordinate_ring_dimension` 把素谱余高度换成商环的 Krull 维数。`minimal_iff_irreducible_component` 用单点闭包和消失理想证明仿射极小素判据与 Mathlib 的素谱不可约分量判据相符。第一版 `PlaneTest` 取非空标准图的仿射坐标环维数为维数见证。后续 `GlobalTest` 已独立处理全局维数。

## 逻辑接口

[ProjectiveSign](../output/lean/Boundary/ProjectiveSign.lean) 保留一组齐次符号条件共同使用的非零比例因子。[Restriction](../output/lean/Boundary/Restriction.lean) 中的实区域性质以原始实平面为载体。在固定可逆基 $B$ 下，复标架用该基表示，实平面仍在原空间中。每一步由原始实边界所有标架的复化得到齐次闭包。由 [ProjectiveReal](../output/lean/Boundary/ProjectiveReal.lean) 的 `actual_component` 将仿射边界的极小素理想送入这个全局闭包，且同一个主图内的全部实点一致。再用开嵌入引理限制诱导实区域，便可按维数递归。

测试只保留 [ABL §2.1、A.1](../input/README.md) 规定的必要条件。图册没有定向，未对有理形式、留数或任何正规化约定作假设。对该测试的否定直接排除包含这些必要条件的加强版。若改变 A.1 的实内点或重选后代，须另证相应的蕴涵。共享 Comparator 缺少完整声明，这一事实不由本单元的测试改变。

## 全局维数

[全局版本](../output/lean/Boundary/Global.lean) 中每个复边界的分量由 `irreducibleComponents` 指定。其维数直接取对应射影点空间的 `topologicalKrullDim`，即 Mathlib 对不可约闭集按包含关系取链长上确界的定义。以下推导没有借助两图函数域相等或一般的开浸入维数定理。

1. [Cone](../output/lean/Boundary/Cone.lean) 按包含关系排列非空射影不可约闭集的齐次标架原像。全空间不可约，因为在所有标架上计算子式后将齐次方程拉回，得到三十二元多项式环中的等式。该环为整环。置换八个外部坐标只需给子式标号重新编号，保留闭性、不可约性与严格包含。
2. [ConeDimension](../output/lean/Boundary/ConeDimension.lean) 的关键是找一个覆盖整条链的共同图。固定非空不可约闭集 $W$，取其中一个非零子式。所有包含 $W$ 的不可约闭集都遇到该图，且由图内的素理想唯一恢复。因此从 $W$ 出发向上的区间严格反序映入十六元复多项式环的素谱。所有这样的区间的链长均不超过十六。另一方面，每个仿射素理想都可按图闭包送回射影不可约闭集。这一过程严格反序，由此得到每个紧化的维数下界。
3. [PointDimension](../output/lean/Boundary/PointDimension.lean) 证明上述齐次标架闭集与真正的非零射影点空间的不可约闭集之间有序同构。遗忘标架时只保留非零子式代表。反向取这些代表的齐次闭包。若一个齐次方程在不可约闭集上不恒为零，把它与某个不恒为零的主子式相乘，就可在一个非零代表处见证两者均非零，故这一对应没有丢掉任何方程信息。
4. `grass_dimension` 给出母簇全局维数十六。在当前母簇全局维数为 $n+1$ 时，仿射图上的子素理想严格包含母素理想，因而其射影闭包是母簇真闭子集。全局维数至多 $n$。图内素链给出至少 $n$，两界一致。`Restriction.descend` 同时输出全局分量、全局和局部维数、全体实点对应和子实区域的逆像等式。逐层使用这一引理即可把全局必要递归限制到实际使用的坐标图。

[最后的类型](../output/lean/audit/Global.txt)中，第 213 行起是全局子分量选择，第 273 行起是闭集有序同构，第 289 行起是母簇维数和逐层限制，第 318–331 行是正数据开反例族与固定尺寸否证。最后三行给出到任意完整题面的传递条件。没有把任何形式的正几何定义声明为公理。

## 固定外部坐标

[Atlas6](../output/lean/Boundary/Atlas6.lean) 的 $Z$ 只出现在行空间像的定义里。由正矩阵首八行给出的基是证明中选择的图，题面没有要求对每个新基重新满足一个独立的递归条件。这个量词区别在以下三个环节消除。

1. [MinorAction](../output/lean/Boundary/MinorAction.lean) 对复标架 $Y$ 与任意复方阵 $B$ 再次使用 OpenAI 的 Cauchy–Binet。$YB$ 的每个子式都是 $Y$ 的有序子式的线性组合。代入保持齐次度。$B$ 可逆时这个作用与取齐次闭包交换。
2. [BasisAction](../output/lean/Boundary/BasisAction.lean) 在齐次不可约闭集上构造保序同构，配合射影点与不可约闭集的对应，保留全局维数和边界分量。[BasisTransport](../output/lean/Boundary/BasisTransport.lean) 同时核验实点、实际边界的所有标架、子区域、闭性和图册。逐层传递至 [Standard](../output/lean/Boundary/Standard.lean) 后，可以对固定母簇和区域检验递归。
3. [OrderedSigns](../output/lean/Boundary/OrderedSigns.lean) 将通常的严格递增 Plücker 标号通过变量重命名纳入计算。满秩保证至少一个有序子式非零。[A1](../output/lean/Boundary/A1.lean) 在整个实子空间内直接使用 Lean 的 `interior`、`closure`。第零维要求复点唯一、实区域是全体实点。正维要求对全部 `child` 的 `boundaryPiece` 继续递归。在此基础上遗忘额外要求才得到以前的 `GlobalRequired`。反方向没有被使用。

[原始类型与公理](../output/lean/audit/Atlas6.txt)第 153–225 行列出实点规则及递归，第 345–382 行列出样本、开族、每一个非空实 Zariski 开集及全称量词传递。主定理没有额外假设。完整带定向和有理顶次形式的外部谓词仍需提供第 378–382 行的蕴涵。

## 复 Grassmannian 的外部对照

[PluckerEquation](../output/lean/Boundary/PluckerEquation.lean) 把所有四元组的子式记为 $x_I$，用 $M_I(x)_{ij}=x_{I[i\mapsto j]}$ 定义一个四行八列的矩阵。若 $x=\Delta(Y)$，Cramer 公式给出 $M_I(x)=\operatorname{adj}(Y_I)Y$。因此每个四元组 $J$ 都有
$$
\det\left(M_I(x)_J\right)-x_I^3 x_J=0.
$$
反之，非零向量 $x$ 若满足这些等式，取 $x_I\ne 0$，则 $M_I(x)$ 的子式向量就是 $x_I^3x$，可恢复同一个射影点。等式在整数上定义，次数为四。这里证明的是齐次方程零点集与标架射影像的相等，不涉及理想的生成元或概形结构。

[ComplexPlane](../output/lean/Boundary/ComplexPlane.lean) 对满秩复标架证明，全部齐次方程相同当且仅当复行空间相同。选择任一非零主子式，上述矩阵左侧的伴随因子可逆，因此可以恢复行空间。用平面的一组基作行又能得到任意四平面。这给出主证明射影点与 Mathlib `Module.Grassmannian ℂ (Fin 8 → ℂ) 4` 的等价，且等价取到精确的行子模。

[ProjectiveEmbedding](../output/lean/Boundary/ProjectiveEmbedding.lean) 将点送到 Mathlib 的 `Projectivization ℂ (Label → ℂ)`。在这一空间上使用齐次主开集给出的 Zariski 拓扑。对于任意满足 `projClosure V = V` 的集合，`line_closedEmbedding` 证明诱导拓扑与主证明所用拓扑一致且像闭。取 $V$ 为母簇时，像恰为上述整系数方程的射影零点集。这里的 Zariski 拓扑只在证明文件局部启用，与实平面上的欧氏商拓扑分开。[审计](../output/lean/audit/Embedding.txt)第 75–84 行、第 117–130 行、第 158–173 行分别核对方程、平面等价和射影闭嵌入。

对照了 [GDM PluckerIdeal](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/FlagVarieties/PluckerIdeal.lean#L441-L530) 的有向标号和二次关系，及 [OpenAI NormalizedGrassmannian](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/NormalizedGrassmannian.lean) 的概形态射接口。前者采用按有限子集排序的外幂坐标，后者使用 Hilbert 构造中的商分类态射。本单元主证明用全部四元组，直接复用 Mathlib 的 [Cramer 与伴随矩阵](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Adjugate.lean) 和 [Projectivization](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Projectivization/Basic.lean)。秩与商子模的对应沿用已移植的 Tau Ceti 对照，见[依赖和许可](../output/lean/DEPENDENCY.md)。
