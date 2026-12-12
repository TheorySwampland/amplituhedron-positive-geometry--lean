# 全部正数据的顶层区域

这一补强针对固定尺寸 $(4,10)$，对每个有序最大子式为正的 $Z$ 成立。它与第四层反例相容。[顶层定理](../output/projection/Projection/Region.lean) 中的 `Region` 由 [A1](../output/lean/Boundary/A1.lean) 明确定义，只保留未定向的拓扑图册及区域条件。不把顶层图册的存在延伸到后代。

## 真实的源和像

[保秩定理](Product.md)允许在整个非负源上取子模的线性像。非负源的定义是存在一个非负标架。给定任意满秩标架，所有有序子式在换行基时都乘以同一非零因子，所以至多需要互换头两行来校正符号。[SourceSign](../output/projection/Projection/SourceSign.lean) 把具有非负代表的条件化为两个闭集之并，不能要求同一子空间的每个标架都非负。

[GrassTopology](../output/projection/Projection/GrassTopology.lean) 证明实平面商拓扑与 Tau Ceti 的实 Grassmannian 同胚，对应不动行子模。其源 Grassmannian 紧，目标 Hausdorff。非负源在满标架商映射下的逆像闭，故它自身闭而紧。开商映射限制到非负源的逆像仍是商映射。[Continuous](../output/projection/Projection/Continuous.lean) 因而只需在标架层检查矩阵乘法的连续性，便得到整个源上的连续映射。其像紧而闭。图内初始区域也闭，于是 [Chain](../output/projection/Projection/Chain.lean) 把四个实后代在初始区域闭包中的包含全部提升到初始区域本身。另见 [Continuous 审计](../output/projection/audit/Continuous.txt)。

## 内点和图册

[FrameCover](../output/lean/Boundary/FrameCover.lean) 通过置换选择任一可逆枢轴块。给定一个满秩代表 $Y$，图中可写成 $U[I\ x]_{1278}B$，其中 $U,B$ 均可逆。固定这两个矩阵，改变 $x$，就得到穿过 $Y$ 本身的连续代表。所有这些开放图覆盖实平面空间，并给出十六维欧氏图册。

[Interior](../output/lean/Boundary/Interior.lean) 选 $LZ=I_8$。若 $C$ 严格正，令 $Y=CZ$。把附近图中的代表 $Y'$ 提升为
$$
C'=C+(Y'-Y)L.
$$
当 $Y'$ 充分接近 $Y$ 时 $C'$ 仍然严格正，且 $C'Z=Y'$。因此严格源的像在顶层内点。对于非负源 $C$，[Smoothing](../output/lean/Boundary/Smoothing.lean) 右乘 $K_t=(\exp(-t(i-j)^2))$。由 GDM 证明，各阶有序方子式对 $t>0$ 严格正，且 $t\to\infty$ 时矩阵趋于单位。对每个四列组应用已核过的平方乘积行列式公式，得 $CK_t$ 所有有序最大子式严格正。这里不假设 $C$ 的低阶子式非负。取极限便得原始像包含于内点闭包。像的闭性给出反向包含。

## 有序齐次符号

[AllLabels](../output/lean/Boundary/AllLabels.lean) 用重复列为零和置换符号将严格递增标号上子式成比例的条件延伸到所有标号。对两个满秩实标架，这与行空间相等充要。[ConeFormula](../output/projection/Projection/ConeFormula.lean) 在 70 个递增 Plücker 标号上取所有形如 $c\Delta(CZ)$ 的向量，其中 $C$ 是任意非负满秩源，$c\ne0$。用实投影定理消去四十个矩阵条目和一个共同标量，得到有限符号描述。

[SignCone](../output/lean/Boundary/SignCone.lean) 用 [OpenAI 的齐次化](../output/lean/Boundary/Homogenize.lean) 对每个多项式引入新变量，次数取其总次数。令新变量为某个标号 $i$ 的坐标。在 $x_i=1$ 的代表上恢复原多项式，在 $x_i>0$ 时各项符号在正缩放至 $x_i=1$ 后保持不变。对所有 $i$ 取有限并。允许从任意代表取一个公共非零比例，便恢复完整的射影条件。[Ordered](../output/projection/Projection/Ordered.lean) 核对由此得到的区域确为原题的像。此处形式化的是存在有限描述，没有列出每条消元后的不等式。

[Region 审计](../output/projection/audit/Region.txt#L100-L122) 同时核对母簇全实点、非空、闭包等式、十六维区域要求和整条四步仿射链。八维开片的存在仍采用正数据开族。

**English.** For every positive matrix at the chosen size, the starting region satisfies the unoriented real conditions used in the proof. Closedness follows by mapping the compact nonnegative source into the Hausdorff target. Strictly positive source frames map to interior points by a continuous linear lift of nearby targets. Right Gaussian smoothing approximates every nonnegative full frame by strict ones using only maximal minors of the source. The sign description is obtained by real projection on the cone of increasing Plücker coordinates, then homogenized on each positive coordinate section. This separates the initial region assertions from propagation to boundary components and from the form axioms.
