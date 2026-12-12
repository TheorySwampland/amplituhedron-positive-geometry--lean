# 草稿索引

这些材料在主工程的 Lake 源码根之外。文件中即使有 `theorem`、`#check` 和 `#print axioms`，也仅说明拟证明或拟检查的内容。已经正式通过的版本及其审计记录见 [状态](../work/STATE.md)。

## 几何补强

在独立副本中按下表将文件映射到 `output/lean/Boundary/<模块名>.lean`，再按实际导入图逐项检查。保留主工程当前文件。已有同名主模块时，以主工程版本为准。

| 路径 | 模块名 | 目标 |
| --- | --- | --- |
| [trace/Trace](trace/Trace.lean) | Trace | 在尚未证明父区半代数性或闭性时，直接追踪 A.1 操作得到的四个实集合。上界使用原始像的闭包。 |
| [trace/Selection](trace/Selection.lean) | Selection | 在前四个实集合有有限符号描述时，选出所有四个余维一分量。 |
| [trace/ActualTrace](trace/ActualTrace.lean) | ActualTrace | 对同一第四实集合，比较八维与十二维开片。第三层外侧由第四括号为负保证，排除整个原始像的闭包。 |
| [basis/PivotTopology](basis/PivotTopology.lean) | PivotTopology | 四平面实商拓扑、目标基变换和图嵌入。 |
| [basis/PluckerTrace](basis/PluckerTrace.lean) | PluckerTrace | 主 Plücker 坐标图中的齐次延拓与复 Zariski 闭包。 |
| [basis/ProjectiveComponent](basis/ProjectiveComponent.lean) | ProjectiveComponent | 从图内极小素理想到全局齐次不可约分量。 |
| [basis/ProjectiveReal](basis/ProjectiveReal.lean) | ProjectiveReal | 实平面与齐次方程组的复点限制。 |
| [projective/HomogeneousPoint](projective/HomogeneousPoint.lean) | HomogeneousPoint | 在非零 Plücker 坐标的射影点空间中用 Mathlib 的 `irreducibleComponents` 复述分量。 |
| [projective/RealPoint](projective/RealPoint.lean) | RealPoint | 从任意非零主子式上的实比值恢复实标架，反过来核对所有实点的比值。 |
| [dimension/Localization](dimension/Localization.lean) | Localization | 实相对内点及其闭包、拓扑图册在开嵌入下的限制。 |
| [sign/Projective](sign/Projective.lean) | ProjectiveSign | 齐次有限符号在任一固定图中的拉回。 |
| [projective/Restriction](projective/Restriction.lean) | Restriction | 射影 A.1 和 P1 必要条件蕴含图内递归。复维数以非空坐标图内的 Krull 维数为证据。 |
| [normal/NegativeSquare](normal/NegativeSquare.lean) | NegativeSquare | 独立抽象局部环准则。尚未构造目标局部环、共轭和非零分母，不给出第四分量的 A.2 结论。 |
| [semialgebraic/Closure](semialgebraic/Closure.lean) | SemialgebraicClosure | 使用 TauCeti 的闭包定理，传播有限符号描述。 |
| [semialgebraic/Image](semialgebraic/Image.lean) | SemialgebraicImage | 使用 TauCeti 的实投影定理，直接从量化源标架得到整个像的有限符号描述。 |

最后两项还需[单独的 TauCeti 依赖](../work/Projection.md)。主否证链从正几何定义读取半代数性，无需这一额外工程。实集合按指定素理想取相对内点和闭包，与这些素理想确为逐层不可约分量是两项逻辑任务。不能单由前者断言后者。

## 原型

各目录的 `Audit.lean` 和同类文件保留局部开发时的检查清单。合并后的检查入口见 [audit](../output/lean/audit/)。`sample` 中另有 Gale 对偶等备选推导。`source` 和 `transversal` 中存有早期直接证明。`inverse/GraphMap-original.lean` 为耗时过长的原版，`inverse/Regular.lean` 是经有理坐标连续性证明开域的原型，现已拆入主工程。`GraphMap-continuity.lean` 和 `FamilyChart-continuity.lean` 是抽象阶数的另一套方案。请勿在共享工作站重复提交旧的长构建。详见 [工作记录](../work/Verification.md)。
