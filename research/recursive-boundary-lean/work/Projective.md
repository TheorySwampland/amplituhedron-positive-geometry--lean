# 从齐次边界到坐标图

[原题](../input/06-tree-amplituhedron-positive-geometry.md)的固定尺寸部分用实平面、复 Grassmann 簇和齐次方程。[仿射主证明](../output/lean/Boundary/Main.lean)在图中完成否证。这里解释两者的桥接。实际检查状态见 [STATE](STATE.md)，特别是最后汇合的状态。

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

[Spectrum](../output/lean/Boundary/Spectrum.lean) 独立核对仿射约定。`coordinate_ring_dimension` 把素谱余高度换成商环的 Krull 维数。`minimal_iff_irreducible_component` 用单点闭包和消失理想证明仿射极小素判据与 Mathlib 的素谱不可约分量判据相符。射影不可约簇以非空标准图的仿射坐标环维数为维数见证。用这一定义时，非空图的维数与射影簇维数相同这一通常事实由维数约定承担。没有在 Lean 中另行从函数域超越次数推出任意两图的维数相同。

## 逻辑接口

[ProjectiveSign](../output/lean/Boundary/ProjectiveSign.lean) 保留一组齐次符号条件共同使用的非零比例因子。[Restriction](../output/lean/Boundary/Restriction.lean) 中的实区域性质以原始实平面为载体。在固定可逆基 $B$ 下，复标架用该基表示，实平面仍在原空间中。每一步由原始实边界所有标架的复化得到齐次闭包。由 [ProjectiveReal](../output/lean/Boundary/ProjectiveReal.lean) 的 `actual_component` 将仿射边界的极小素理想送入这个全局闭包，且同一个主图内的全部实点一致。再用开嵌入引理限制诱导实区域，便可按维数递归。

测试只保留 [ABL §2.1、A.1](../input/README.md) 规定的必要条件。图册没有定向，未对有理形式、留数或任何正规化约定作假设。对该测试的否定直接排除包含这些必要条件的加强版。若改变 A.1 的实内点或重选后代，须另证相应的蕴涵。共享 Comparator 缺少完整声明，这一事实不由本单元的测试改变。
