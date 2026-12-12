# Atlas 6 核验交付

## 结论

按 ABL 附录 A.1 在**整个实点集**中取内点和子区、再由 P1 递归的读法，[原题](../input/06-tree-amplituhedron-positive-geometry.md)所要求的非空实 Zariski 开集在 $(k,n)=(4,10)$ 不存在。Lean 已给出足以推出这一否定的无附加假设定理。共享 Comparator 的 [#6 状态](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/problem/0006-tree-amplituhedron-positive-geometry/status.toml)仍为 `Blocked`，无原题官方声明可比对。以下带规范形式的完整表述是本单元的坐标化候选，等价性审阅范围见下表。

[合并源码](../output/projection/Projection.lean)和[终验](../output/projection/audit/Final.txt#L418-L521)在同一环境导入下列结果。命名空间从 `Boundary` 起。

| 入口 | 量词和内容 |
| --- | --- |
| `Atlas.initial` | 每个 $k\ge1,\ n\ge k+4$ 及每个正矩阵。实像是 Mathlib 非负源子空间经 $W\mapsto WZ$ 的全部值域。初始对满足复维数、正规性、实闭性、有限符号及实内点闭包等要求，整个实内点有光滑定向。 |
| `Universal.all_positive` | 每个正 $10\times8$ 矩阵。给出四次真实分量选择、赋值、两侧逼近和同一第四内点的双维开片。[完整类型](../output/projection/audit/Final.txt#L418-L434)和[三斜率证明](Universal.md)可单独复核。 |
| `Atlas.on_positive` | 在上述尺寸，初始条件和定向仍成立，递归图册、未定向递归与逐层正规性分别失败。固定任一定向和任一形式类也不能满足带 P2 的本地定义。 |
| `Atlas.generic_input` | 正矩阵集合欧氏开，包含整数样本。每个非空实 Zariski 开集都命中这样的反例。全部 80 个实条目允许独立变化。 |
| `Atlas.no_atlas_family` | 直接否定原尺寸与矩阵量词下的最小递归图册条件。结论不含关于形式、留数或正规性的假设。 |
| `Atlas.no_oriented_family` | 同样的量词，显式量化定向和有理形式类。对本地定义保留或放下正规性要求均给出否定。 |

## 如何核查

1. [题面、版本和输入散列](../input/README.md)固定原题提交 `a722fedb`、ABL v2、缓存 `10884f6` 与[自足稿](../input/four-wall.tex)。[Universal](Universal.md#原稿对应)将自足稿和后续 `9004dfc0` 复核与本次实现逐项对应。四步正交象限和实图的细节见[对应表](Correspondence.md)。
2. [Grassmannian](Grassmannian.md)说明 Mathlib 将秩参数取为商的维数，故源和目标的参数分别为 $n-k$ 与 $4$。实际子模映射、原始 $CZ$ 的行空间和实射影坐标三者一致。[初始配对](Initial.md)与[全局实内点定向](Orientation.md)保证反例不由初始几何缺失造成。
3. [实际四层](Witness.md)从前一层整个真实边界的复 Zariski 闭包选取不可约分量。每次下降一维，复维数为 $15,14,13,12$，每层实内点都有相应维数开片并生成复分量。选择过程没有假设父层通过正几何检验。每个第四实区点有非负源，位于第三实边界，可从第三内点和第三实部内的区域外侧逼近。
4. 第四内点还含八维相对开片。[维数不相容](../output/projection/Projection/Patch.lean)排除覆盖整个内点的任何固定维数图册，特别排除 A.1 要求的十二维图册。另一条论证在同一八维片的每一点检验[复局部环不整闭](ChartRing.md)。[任意维数的未定向等价](Recursion.md)与[原题全称量词](ProjectiveA1.md)说明为什么仅有图册条件的失败已足够。
5. [依赖及许可](../output/lean/DEPENDENCY.md)、[补充工程与恢复步骤](../output/projection/README.md#restoration)、[实际核验记录](Verification.md#合并终验)记录工具链、缓存边界和传递公理。第一轮阅读可从 `Final.lean` 及其同名输出入手。`draft/` 是历史材料，不参与上述构建。

## 仍须数学审阅的界面

| 对应处 | 已实现的精确选择与范围 |
| --- | --- |
| A.1 实点与维数 | 普通实射影商拓扑，子区在全体实点中先取内点再取闭包。最小条件只要求该内点有指定维数的拓扑图册。[完整本地候选](Canonical.md)加光滑浸入和定向。没有单独实现一般半代数维数理论，也没有声称前三个子区的全部内点是流形。 |
| A.1 诱导方向 | 测试全部可用光滑半空间参数化，规定末坐标向内。不额外要求每个奇异点存在半空间图。 |
| A.2 复正规性及放宽 | 在每个非空标准仿射图检验复坐标环为整闭整环。`false` 只撤去逐层正规性要求，仍沿用 A.1。先删低维片再闭包会改变结果，[对照实验](TwelvePatch.md#放宽取集规则的比较)在样本邻域给出非空真子集。正规化、预删奇点、重新定义子区或分支留数均须另立命题。 |
| §2.1 P2 与 A.3 | 有理形式按共同稠密开集上所有解析图的拉回相等取商。在适配坐标中取右置 $dz/z$，要求一般点的对数系数解析延拓且限制为子形式。唯一性固定定向。[初始目标](FieldForm.md)已与函数域 Kähler 顶次形式建立双射。[射影区间](Interval.md)在同一定义下验证唯一形式和端点符号。一般奇异后代上与概形光滑轨迹、内蕴有理形式及留数的等价仍待审阅。 |

上述待审事项没有进入纯 A.1 维数矛盾的假设。对外部题面做判断仍需核对原文是否确实要求这些实内点和递归规则。所有结果保留在本单元，未向共享 Comparator 提交候选定义。

## English summary

For every real $10\times8$ matrix with positive ordered maximal minors, the full projected nonnegative Grassmannian has a flag of four actual recursive boundary assignments. The complex dimensions drop from sixteen to twelve. The same fourth assigned interior contains relatively open patches of dimensions eight and twelve. Every point in the assigned region comes from a nonnegative source and admits approaches from both sides of the third boundary. The dimension obstruction violates the manifold requirement in A.1 propagated by P1. Independently, at every point of the eight-dimensional patch a standard complex chart and the corresponding local ring fail integral closedness.

The positive inputs form a nonempty Euclidean open set meeting every nonempty real Zariski open set. This refutes the necessary condition with the original universal quantifiers. The [combined statement](../output/projection/Projection.lean) also negates a local oriented formulation with the [specified residue conventions](../output/projection/CANONICAL.md). Comparison on singular descendants remains a question of interpretation. The shared Comparator is blocked for lack of an official declaration.
