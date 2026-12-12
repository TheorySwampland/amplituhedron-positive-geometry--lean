# 半代数投影的独立路线

## 使用目的

A.1 与 P1 的否证只需要假设正几何成立时，父对有半代数描述。它们各自的定义已经给出这一点。[有限符号引理](Sign.md)将真实边界限制在母复簇的真代数子集内，配合严格素链即可认定四个极小素理想。因此主证明无需实闭域量词消去。

若要在完全不假设前几层正几何成功时也证明每次切割都是实际边界分量，另一个办法是先证明源像半代数，再逐层传播。以下接口是在本机和上游复查后的具体候选。它们没有进入主依赖图，传递公理尚未在锁定的工程中复核，不能视为已通过的 Lean 结果。

## 源码与版本

* Google DeepMind [SemialgebraicProjection](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/RealClosure/SemialgebraicProjection.lean#L476-L513) 给任意有序实闭域上的投影实例。这里仅需实数，进一步查到它使用的 TauCeti 库有实数专用版本。
* TauCeti [Basic](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Geometry/RealAlgebraic/Semialgebraic/Basic.lean#L443) 导出有限符号描述。[Image](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Geometry/RealAlgebraic/Semialgebraic/Image.lean#L158) 的 `setOf_exists_sumElim` 需要消去坐标集有限且系数环有 `HasSemialgebraicProjections` 实例。[CAD.Existence](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Geometry/RealAlgebraic/CAD/Existence.lean#L107) 在实数上通过柱形代数分解构造实例。[Topology](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Geometry/RealAlgebraic/Semialgebraic/Topology.lean#L165) 证明欧氏闭包的半代数性。
* 旧索引提交 `d91980bd` 使用 Lean 4.36.0。2026-12-12 04:22 UTC 查询的[提交 e0c9948c](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c) 已用 4.37.0-rc1，但[清单](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/lake-manifest.json)中 Mathlib 为 `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`。主工程锁 `31ce06ea`。不混用不同版本的编译产物，也不更换题面仓或本单元的锁。上游[缓存说明](https://taucetiproject.org/index.html)提供包级恢复，当前本机优先保障 Ising，尚未启动该独立依赖图的构建。两次核对的许可证 SHA-256 同为 `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1`，见 [Apache-2.0](../draft/basis/TauCeti-LICENSE)。

## 桥接

[源像草稿](../draft/semialgebraic/Image.lean)使用图坐标 $x$ 和四十个源标架条目 $u$。以 $C$ 表示源标架，$P,F$ 为 $CM$ 的两块。约束为全部有序四阶子式非负，至少一个严格正，$\det P\ne0$，以及 $Px=F$。后两项合起来恰是目标行空间在图中的坐标条件。只消去 $u$，保留任意固定的 $M$。

[闭包草稿](../draft/semialgebraic/Closure.lean)用 Noether 性把复消失理想换成有限生成元。每个复系数多项式在实点的实部和虚部分开测试。相对内点满足 $\operatorname{int}_A S=A\setminus\overline{A\setminus S}$，所以欧氏闭包定理与布尔运算即可传播到四个真实区域。最后调用 [Selection](../draft/trace/Selection.lean)。这是独立几何补强，主证明不使用这些草稿作为前提。

## 与锁定版本匹配的上游

再次沿 Tau Ceti 的 `lake-manifest.json` 历史查找，找到介于上述两个版本之间的[提交 e0e414ce](https://github.com/TauCetiProject/TauCeti/commit/e0e414ce57522ba17560057ad0d7f2edab91bf0c)。此时已具备实数柱形代数分解和半代数投影，Lean 和 Mathlib 恰好与题面仓一致。实际核对了全部九个 Lean 包的名称与提交。此提交的 [Apache-2.0](../output/lean/license/TauCeti-LICENSE) 与原先移植所存许可逐字节相同。故保留主工程依赖不变，另在 [output/projection](../output/projection/) 以相对路径引用主工程并直接引用此版 Tau Ceti。原先两份草稿仍保持当时的版本说明。

| 用途 | 上游直接调用 |
| --- | --- |
| 符号标准形 | [Semialgebraic.Basic](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/RealAlgebraic/Semialgebraic/Basic.lean#L441-L449) 按有限个多项式在实输入上的符号决定成员资格。 |
| 实投影 | [CAD.Existence](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/RealAlgebraic/CAD/Existence.lean#L90-L108) 的实例供 [Image](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/RealAlgebraic/Semialgebraic/Image.lean#L154-L164) 调用。消去有限个坐标，系数是实数。 |
| 欧氏闭包 | [Semialgebraic.Topology](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/RealAlgebraic/Semialgebraic/Topology.lean#L141-L179) 使用有限变量和实数的通常拓扑。 |
| Grassmannian 的拓扑 | [Basic](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Grassmannian/Basic.lean#L239-L276) 的开商映射，[Plucker](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Grassmannian/Plucker.lean#L73-L94) 的 Hausdorff 性和 [Orthonormal](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Topology/Grassmannian/Orthonormal.lean#L349-L376) 的紧性。 |

上游文件仅随本机 `work/.cache` 取用，不把绝对路径列入正式依赖清单。导入闭包中投影部分有 128 个 Tau Ceti 模块，Grassmannian 部分另有 48 个。后者的 `admit` 一次文本命中是英文注释中的动词。以上是依赖核对，实际验收另见 [Verification](Verification.md)。
