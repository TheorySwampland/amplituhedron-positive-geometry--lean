# 同一射影反例中的全部实赋值

本页记录样本邻域阶段。[全正矩阵证明](Universal.md)现已对每个正的 $10\times8$ 矩阵建立同一对障碍。

## 最终结论

[Witness](../output/projection/Projection/Witness.lean) 与[类型审计](../output/projection/audit/Witness.txt#L194-L270)完全使用最终递归中的实、复射影点空间。取 $(k,n)=(4,10)$。

* 每个正外部矩阵的初始对都满足未定向 `Region` 的每个字段，包含完整十六维图册。给定的实区域恰是全部非负源平面所成映射的值域。[TreeSigns](../output/projection/Projection/TreeSigns.lean) 的有限齐次符号结论对一切尺寸都成立。它将一个共同的实缩放量与源矩阵条目放在一起，用所有 $\lambda\det (CZ)_I$ 的多项式映射取像，再删去零向量。这使得有投影退化的矩阵也适用于符号结论。原题的正数据和尺寸条件确保没有源平面在这一步丢失。
* 每个这样的正矩阵都有 [Flag](../output/projection/audit/Witness.txt#L14-L100) 中的四层链。复分量的全局 Krull 维数从 16 依次降到 15、14、13、12。选择在上一层真实边界的整个复 Zariski 闭包中作出。每个实区域按 A.1 的完整实部赋值，真包含于父区，全部点能从父内点和父实部中的外侧逼近。每一层都有一个维数等于复维数的非空实开片。每个复分量均由自己的实内点生成。[Face](../output/projection/Projection/Face.lean) 先完成初始对的射影比较，在每个分量上应用[一般继承定理](Recursion.md)。没有假设前面几级实内点全是流形。
* 在一个包含[整数样本](../output/lean/Boundary/Basic.lean)的正数据欧氏开集内，选中链的第四实内点还含八维实开片。它与十二维开片都是同一赋值的相对开片。每个第四子区点都来自真实非负源，落在第三边界上。对应[自足稿](../input/four-wall.tex) §2 至 §4 及[工作稿实内点路线](../input/attempt/work/real-interior.md)，本核验对八维开片使用欧氏开族，未把结论扩大到一切正矩阵。
* [Patch](../output/projection/Projection/Patch.lean) 将两个实图在公共点过渡，产生两个非空欧氏开集间的局部同胚。在两个方向应用[维数不等式](../output/lean/Boundary/Dimension.lean)。于是同一个非空相对开片不能有两个不同固定维数的图册。故即使允许逐矩阵、逐链另选任一自然数维数，也不能为该第四内点集整体取得固定维数的图册。允许不同连通分支采用不同实维数是另一条件，A.1 要求整个内点具有指定维数。
* [open_witnesses](../output/projection/audit/Witness.txt#L244-L252) 与 [witness_in_every_open](../output/projection/audit/Witness.txt#L253-L261) 同时保留正数据开族和原题实 Zariski 开集。由 [Witness.fails](../output/projection/audit/Witness.txt#L234-L241)，同一条链已否定图册递归、未定向区域递归及[带定向和 P2 的坐标题面](Canonical.md)的两种正规性读法。这里的反例不引用正规性障碍。

## 上游

本批直接使用 [Tau Ceti 的有限坐标多项式取像](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/RealAlgebraic/Semialgebraic/Image.lean#L192-L197)，传递的投影条件在实数域已有实例。维数比较复用[已移植的 GDM Borsuk–Ulam 证明](Dimension.md)及 Mathlib 的 `ChartedSpace.comp`、`OpenPartialHomeomorph.trans`，无需导入一般域不变定理。本批未增加外部依赖，类型和传递公理包含在同一审计中。

**English.** The projective initial pair satisfies the entire unsigned initial-region test for every positive external matrix of size $10\times8$. Every such matrix has a chain with dimensions $15,14,13,12$ selected by the actual A.1 recursion. All assigned points are in the previous boundary and have approaches from both sides. Each real interior generates its complex component and contains an open patch of the expected dimension. In an open family of positive data the fourth interior also has an eight-dimensional open patch. Both dimensions occur on the same assigned region. No single Euclidean model dimension works there, even if one is allowed to choose it separately for each flag. Every nonempty real Zariski open set meets this family.
