# 四层射影分量的实区域

本节将[初始区域](Region.md)与[四个真实分量](Projection.md)接到同一条链上。核验入口是 [Flag](../output/projection/Projection/Flag.lean)。固定 $(k,n)=(4,10)$，对所有正数据先做下述构造。最后一段的八维开片只用一个非空欧氏开族。

## 每个复分量都由自身的实内点生成

令 $J$ 为已经冻结的坐标，$P_J$ 为该参数面的复消失理想。保留其余开口严格为正的片。反解在该片上将实簇上的点送到冻结的切片，严格不等式在邻域内仍然成立。由真实子区对整张非负切片的包含，就得该片属于子区的相对内点。它给出一个非空开片，同胚于 $\mathbb R^{16-|J|}$ 的开集。该片的复消失理想仍为 $P_J$，故整个实内点集也有这一理想。参见 [FaceDensity](../output/lean/Boundary/FaceDensity.lean)。

由[图内闭包公式](Projective.md)，实内点的复射影闭包与选中分量在这张图上相同。对在内点上消失的齐次方程，可先乘枢轴子式延拓到整分量，再用不可约性和该图非空去掉这个因子。[Realization](../output/projection/Projection/Realization.lean) 随即将结论运回原始坐标。这里既没有假设其他实点光滑，也没有预先按实维数筛选取内点的空间。

[OrderedClosure](../output/lean/Boundary/OrderedClosure.lean) 把重复标号换成零，把其余四元组换成带有置换符号的递增标号。这个代换保持齐次度和任一标架上的取值。[RealEquations](../output/lean/Boundary/RealEquations.lean) 在实标架上把每个复齐次方程拆为同次数的实部和虚部方程。所得实系数方程族生成的理想由其中有限个方程生成，复点上的共同零集不变。因此除 Grassmannian 自身的[整数方程](../output/lean/Boundary/PluckerEquation.lean)外，每个选中分量只需 70 个递增 Plücker 坐标上的有限个实齐次方程。此处给出存在证明，未逐个打印消元后的方程。

## 全局传播

[RealOperation](../output/projection/Projection/RealOperation.lean) 使用满秩标架到实平面的开商映射。令 $R(S)$ 为 $S$ 中所有平面的全部实标架，以矩阵的 32 个条目作坐标。商映射的逆像与闭包交换。把满秩开集嵌入全部条目空间时，须与相对操作的母集相交，因而
$$
R(A\cap\overline{S})=R(A)\cap\overline{R(S)}.
$$
这也给出相对内点、相对内点的闭包的准确公式。单独取全部矩阵空间中的闭包会多出奇异标架。

[FrameSigns](../output/projection/Projection/FrameSigns.lean) 以所有有序最大子式不全为零检验满秩。齐次实方程切出的簇的实部在平面空间中闭，标架集合半代数。初始区域已经有这种标架描述。[RegionSigns](../output/projection/Projection/RegionSigns.lean) 将半代数标架集按所有递增子式取像。把标架的第一行乘任一非零实数便实现任一共同缩放，包括负缩放。用实投影定理和正坐标截面上的齐次化，得到 §2.1 要求的有限齐次符号描述。

若 $A=X(\mathbb R)$，$S$ 闭、包含于 $A$，又是相对内点 $I$ 的相对闭包，则
$$
\partial S = S\cap\overline{A\setminus S}
            =\overline I\cap\overline{A\setminus S}.
$$
[Descendant](../output/projection/Projection/Descendant.lean) 证明边界闭，且按 A.1 在子分量实点上作内点和闭包所得区域仍包含于这个边界。它闭、是自身相对内点的相对闭包，且有半代数标架集。这些性质从父区传播到孩子，仅需新的复分量有实方程。[Assigned](../output/projection/Projection/Assigned.lean) 再利用维数下降和非空内点，给出复分量及实区域逐步真包含。因此**选中子区的每一点**都能从父区内点及母实簇中父区以外的点双侧逼近。

## 终点

[FullFlag](../output/projection/audit/Flag.txt#L93-L141) 保存初始区域和四个子对。每步都在上一步整个实际边界的射影 Zariski 闭包中取不可约分量，并作原定义的实赋值。各实内点集都有一个与全局复维数匹配的开片，依次为 16、15、14、13、12 维。这给出下界及真实局部维数。没有独立计算半代数集的最大维数，也未声称前三个子区的整个实内点集都是流形。

[Assigned.region_iff](../output/projection/audit/Flag.txt#L189-L194) 表明，在所检验的未定向 `Region` 的各个字段中，只有全实内点集上的图册还需检查。[flags_open_family](../output/projection/audit/Flag.txt#L262-L270) 在样本的共同正数据邻域内给出同一条链第四内点集的八维和十二维开片，排除了这个图册。即使只要求核查满足上述全部实性和可达性条件的链，[no_open_for_flags](../output/projection/audit/Flag.txt#L271-L282) 也排除了原量词下的非空实 Zariski 开集。A.2 局部环与[改变取集方式](TwelvePatch.md)各有独立结论。没有使用任何正规性假设来排除图册。

**English.** The complex closure of each assigned real interior is exactly its own projective component. The positive part of the remaining wall coordinates already gives its entire vanishing ideal in the chart. Irreducibility extends this to the projective component, whose homogeneous equations can therefore be chosen over the reals. All assigned regions are closed, semialgebraic with homogeneous sign descriptions, and equal to the closures of their relative interiors. Every point of each child is approached by both the interior and the exterior of the preceding region in its real locus. Each child contains an open patch of the expected dimension. In a common open family of positive external matrices the last interior also contains an eight-dimensional open patch. Its failure of the twelve-dimensional atlas is independent of P2 or a normality assumption.
