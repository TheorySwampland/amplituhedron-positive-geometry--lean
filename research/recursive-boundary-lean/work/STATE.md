# 进度

以 [ENTRY](../ENTRY.md) 和 [输入](../input/README.md) 为准。2026-12-12 03:10 UTC 启动。固定的 `four-wall.tex` 与缓存提交 `6e83ecdb` 一致。共享 Comparator #6 仍是 `Blocked`，没有官方 Lean 声明可供比对。

## 本轮交付

从 [Result](Result.md) 与[合并声明](../output/projection/Projection.lean)进入。源码基于 `790cd01` 的全正矩阵证明，终验见[打印结果](../output/projection/audit/Final.txt#L418-L521)和[复现范围](Verification.md#合并终验)。截至 2026-12-12 09:37 UTC，已完成原题量词、子空间像和初始定向的合并验收。按协调端收尾指令不再扩展证明，也未整套重建。正式源码无待编模块。历史试验留在 `draft/`。下列各节按时间保留原有进度，早期的待验项与开族限定须对读后续记录。

## 2026-12-12 03:48 UTC

已过的最大导入范围截至本节时间为 [output/lean/Boundary](../output/lean/Boundary/) 中 35 个独立模块、4,180 行，其中 OpenAI 的 Cauchy–Binet 节选 56 行。另有 [PaperLib](../output/lean/PaperLib/Topology/BorsukUlam/ORIGIN) 最小裁剪移植 1,768 行。按物理源码行计数，含注释和空行，未把草稿、审计输出、依赖缓存和原始文献算入。这是提交到 `4c98696` 的范围，后续工作树可能另有尚未核验的源码。

* [Generic](../output/lean/Boundary/Generic.lean)、[Sample](../output/lean/Boundary/Sample.lean) 与 [Normalize](../output/lean/Boundary/Normalize.lean) 已过。样本的全部最大子式、正数据欧氏开性、实 Zariski 开集与欧氏邻域相交、首八行归一化与连续性分别落实。
* [Bracket](../output/lean/Boundary/Bracket.lean)、[Witness](../output/lean/Boundary/Witness.lean)、[ParameterOpen](../output/lean/Boundary/ParameterOpen.lean) 给出所有源的必要符号、严格参数上的实际非负源、相邻变换和四个见证子式、独立行参数的反解。尚须对接到目标行空间上的局部象限。
* [Affine](../output/lean/Boundary/Affine.lean) 实现仿射实内点、复消失理想、极小素分量、Krull 余高度与 P1 必要递归。[Sign](Sign.md)、[Rational](Rational.md) 与 [Continuation](../output/lean/Boundary/Continuation.lean) 已给出半代数边界的严格包含、分量判据、实开片的复消失理想延拓与素性。具体四层仍待核验。
* [Reach](Reach.md)、[ClosedLeaf](../output/lean/Boundary/ClosedLeaf.lean)、[Transversal](../output/lean/Boundary/Transversal.lean)、[Central](../output/lean/Boundary/Central.lean) 和 [LocalDimension](../output/lean/Boundary/LocalDimension.lean) 已分别给出开口和闭口两片投影像、负判别式与实秩障碍、线性坐标延拓及实流形的维数冲突。实际上一层边界和第四层实点方程还要接通。

### 核验方式

工作目录为 `output/lean/`。本机使用与题面仓一致的 Lean 4.37.0-rc1 和 Mathlib 31ce06ea，借助本地 Lake overrides。执行 `../../work/check lake build Boundary.<Module>` 时，检查脚本先防止同端重复提交，再对实际命令加锁。一次只核一至两个增量模块。共享队列等待时间与 Lake 单模块耗时分开，codex1 消耗来自所有并发工作。首批 Basic 为 8.2 秒。原版 GraphMap 因内核约化阻塞约 574 秒，核实进程与无新增输出后按协调端授权仅发 SIGTERM 给该 Lean 子进程，保留[原稿](../draft/inverse/GraphMap-original.lean)。锁正常释放。后续改用抽象维数与显式复合参数。

### 续接

[主入口](../output/lean/Boundary/Main.lean) 在目标链全部编过以前只代表拟检验的陈述。依赖顺序是 `Flag → Orthant → FourStep`、`PivotTest → RowFamily → PhysicalChart`、`CoreLimit → ReachLimit → CenterChart`、`Extension → LeafRow` 和 `Reflection → Opposite`。最后由 `Defect` 合并，再用 `Necessary`、`AtlasChart` 回到原始矩阵量词。检查每项的实际构建与传递公理，勿根据草稿宣称已证。A.2 正规性仅作独立路线，P2 有理形式和完整定向尚未写成 Lean 定义。

## 2026-12-12 04:02 UTC

初步构建扩至 37 份本地模块（4,398 行，含 56 行 OpenAI 节选），另 1,768 行 GDM 依赖。新增 `RowPositive`（2.3 秒）和 `Reflection`（5.0 秒）。[证明对应](Correspondence.md) 和 [英文说明](../output/lean/CORRESPONDENCE.md) 已保存。后续主链源码已写，包括必要条件、显式四步消失理想、两侧极限及回到原始量词。下表是此刻的**未验**范围，后续以新记录为准。

| 路段 | 初稿或修订稿 |
| --- | --- |
| 实开族 | OpenData、ClosedData |
| 四步递归 | Flag、Orthant、FourStep |
| 行空间与双向约束 | PivotTest、GraphMap、FamilyChart、RowFamily、Factor、RowOrthant、PhysicalChart |
| 实秩与内点 | RowEquation、Separation、ChartData、Extension、LeafRow |
| 可达极限和排除侧 | CoreLimit、ReachLimit、CenterChart、Opposite |
| 汇合 | Necessary、AtlasChart、Defect、Main |
| 可选十二维开片 | SlicePatch、TwelvePatch |

Owner 在 03:50 UTC 将资源优先级调整至 Ising 全律唯一性。各子代理均结束，旧队列最后一条命令已自然释放。现在按[验收约定](Verification.md)只保留直接影响交付的短核验，不启动大型重建和整套重放。04:02 UTC 时首批独立类型与公理审计在单队列等待。共享 codex1 周余额于约 03:56 UTC 查询为 45%，不据此计算本项消耗。

## 2026-12-12 04:19 UTC

局部构建通过 41 个 `Boundary` 模块共 4,916 行，其中 OpenAI 节选 56 行。独立的 GDM 依赖仍为三个模块 1,768 行。相较上一节新通过四个模块、净增 518 行。Lake 报告 `Necessary` 10 秒、`Flag` 8.3 秒、`Orthant` 12 秒、`FourStep` 3.9 秒。单队列另有数分钟等待。首次类型审计打印了 103 条定理的传递公理，均只列 `propext`、`Classical.choice`、`Quot.sound`。这次命令因排版选项 `pp.width` 无效返回非零。已移除选项并增加四个新模块的审计，待重新验收。

* [维数](../output/lean/Boundary/Flag.lean)从有理双向图与开窗口直接算出各坐标截片复闭包的 Krull 维数。它不假设边界递归成功。
* [局部象限](../output/lean/Boundary/Orthant.lean)和[四层](../output/lean/Boundary/FourStep.lean)证明对任一满足双向象限判据的图，若 `Required 16`，则按真实相对边界闭包取分量，并按 A.1 取实内点再取闭包，四层后必有 `Required 12`。这一步仍需对实际像证明象限判据。单看四个子式的等式不能替代该判据。
* [必要条件](../output/lean/Boundary/Necessary.lean)保留每对整数、每组原始外部矩阵、每个容许基和图的量词。原题到这个条件的书面对应见 [Correspondence](Correspondence.md)。从该条件推出矛盾以及更完整的射影桥接均尚未核验。
* [独立恢复说明](../output/lean/README.md)与审计入口在工程内。主模块尚未编过。`Boundary` 中尚有 23 个文件 3,170 行待验，其中两份用于另一个十二维实开片。共享账号在本节前发生周额度重置，04:08 UTC 读取 codex1 周余额为 96%，不计作本项资源消耗。

## 2026-12-12 04:31 UTC

已过 47 个 `Boundary` 模块，共 5,613 行，含 56 行 OpenAI 节选。GDM 三个依赖共 1,768 行。自 04:19 净增已过部分 697 行。新通过 `OpenData` 2.5 秒、`ClosedData` 3.4 秒、`PivotTest` 8.2 秒、`RowFamily` 2.3 秒、`RowEquation` 13 秒、`Separation` 6.1 秒。第一批[类型与公理审计](Verification.md#首次合并验收)返回码 0，136 项只有三个标准公理。原题仍为 `Blocked`。04:20 UTC 共享周余额为 90%。

* `RealZariskiOpen.meets_bothData` 已经选择同一组原始正数据与两张图。单独的 `not_required_of_rowEquations` 从指定实点上的秩方程与第三层真实边界推出第四层 A.1 失败。两项中间的几何输入仍需从实际矩阵像推出。
* 仅待主线的双向有理图、物理括号因子与象限、秩方程的复延拓、真实可达极限和反射、实图汇合与回接。原先 17 份待验文件在有理图简化后共 2,389 行，含另一个十二维实片的两份补强。另在撰写全尺寸源标架秩判别，不计入该数。
* [额外推导](../draft/README.md)保存在工程外，特别是 [TauCeti 投影接口](Projection.md)。此处区分由正几何假设保证四层选择、在没有任何正几何假设时直接识别四层选择，以及单独追踪四个指定素理想的实区域。
* 04:19 UTC 复读了[后续纸面审稿记录](https://github.com/TheorySwampland/research-atlas-cache/blob/9004dfc00d6c69adc15428390cb2fd32b378321c/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/review.md)。自足稿 `four-wall.tex` 的 SHA-256 未改。纸面主张覆盖每个正矩阵。这里按原题的量词证明存在开放反例族，范围须分开。

## 2026-12-12 04:41 UTC

已过 59 个 `Boundary` 模块、7,582 行，含 56 行 OpenAI 节选，另有三个 GDM 模块 1,768 行。自上次合并验收增加已过模块 12 份、1,969 行。各批在单队列独立释放，Lake 报告的单模块耗时如下。

| 通过模块 | 耗时（秒） | 对应结论 |
| --- | --- | --- |
| GraphMap、FamilyChart | 12、9.6 | 在两边不为零的分母域上取得双向有理图 |
| Factor、RowOrthant、PhysicalChart | 8.8、2.3、3.4 | 实际目标行空间像在局部恰为正交象限，包括对全部原像的负侧排除 |
| CoreLimit、ReachLimit | 16、2.6 | 开口正和开口零的两类真实源标架退化 |
| Extension、ChartData | 11、3.0 | 三阶子式经清分母延拓，图基点与实内点冲突对接 |
| Opposite、CenterChart | 4.6、3.3 | 反射点保留前三壁的实簇条件，两个极限都在指定坐标图中 |
| LeafRow | 12 | 从实际四叶标架推出秩方程的生成集条件 |

`Defect` 首次汇合时遇到一个闭包引理名和矩阵定义展开深度问题，已修改待验。`Main`、`AtlasChart` 和新增的全尺寸秩判别尚未完成核验。另有 `SlicePatch`、`TwelvePatch` 与 `Spectrum` 三份几何说明模块待验。主线以实际输出为准。目前直接核过的类型和传递公理仍以 04:31 的 [136 项](../output/lean/audit/Kernel.txt) 为界。04:37 UTC 读取 codex1 周余额 84%，属于共享账号。

## 2026-12-12 04:45 UTC

**仿射必要条件的否证链已编译、已审计。** [Main](../output/lean/Boundary/Main.lean) 的递归本地导入闭包为 63 个 `Boundary` 模块 7,904 行，含 OpenAI 的 Cauchy–Binet 56 行。另有三个 GDM 模块 1,768 行。共 9,672 行，不含审计、补强和草稿。相较 04:41 新过四个模块 322 行。Lake 报告 `FrameRank` 8.5 秒、`AtlasChart` 3.6 秒、`Defect` 10 秒、`Main` 3.2 秒。把同一归一化数据的窗口、象限、第四片等式与第三层包含合在 `DataChart`，在一般数据上构造后实例化，避免内核在具体八阶矩阵上展开深层定义。

* `lake build Boundary.Main` 返回 0，随后 `lake env lean audit/Result.lean` 返回 0。均由 [check](check) 逐项排队。后一次的[原始输出](../output/lean/audit/Result.txt)含 49 项，只有 `propext`、`Classical.choice` 和 `Quot.sound`，无诊断。
* `Boundary.open_counterexample` 在全部 80 个实矩阵条目的空间中给出包含样本的欧氏开集，每个矩阵同时正且违反 `Necessary 4 10`。`Boundary.counterexample_in_every_open` 量化每个非空实 Zariski 开集。`Boundary.generic_failure : ¬Boundary.GenericRecursion` 没有额外假设。
* `Necessary` 精确位于仿射图上。完整原题传给任意外部谓词的 `Boundary.transfer` 仍有显式蕴涵前提。射影限制目前仍有书面论证和尚未编译的分层草稿。下阶段优先核验射影分量、实拓扑限制与全局 A.1 必要递归。A.2 路线独立，不用于本结论。原题 Comparator 仍为 `Blocked`，没有完整的定向及 P2 题面。

## 2026-12-12 04:56 UTC

**第一版射影必要条件已编译、已审计。** [ComponentTest](../output/lean/Boundary/ComponentTest.lean) 的递归导入闭包有 71 个本地模块 9,236 行，另三个 GDM 模块 1,768 行。它复用仿射证明的公共部分，不能与上一节数字相加。[Projective 审计](../output/lean/audit/Projective.txt) 在该图外还导入了 [实点对应](../output/lean/Boundary/PlanePoint.lean) 和[素谱判据](../output/lean/Boundary/Spectrum.lean)。42 项类型和传递公理查询已通过。第一版射影条件以非空仿射图内的 Krull 维数为射影维数见证，后续工作用全局不可约闭集链复核。详见 [Projective](Projective.md)。

* `planes_failure` 已否定以实四平面为载体、由实际边界的全部齐次方程取复闭包、在射影点空间按 Mathlib `irreducibleComponents` 递归的 A.1 必要测试。没有定向和 P2 假设。中间的 `restrict_required` 将整个递归限制到指定仿射图，保留子实点内点与闭包。
* `real_equiv` 给出对任意齐次闭集，实平面载体与实 Plücker 比值点的集合等价。欧氏拓扑由满秩标架商给出，复分量用齐次主开集拓扑，二者始终区分。
* 增量时间为 `Spectrum` 8.5 秒，`PivotTopology` 8.1 秒，`Localization` 2.4 秒，`ProjectiveSign` 3.7 秒，`PluckerTrace` 7.7 秒，`ProjectiveComponent` 2.2 秒，`ProjectiveReal` 8.5 秒，`HomogeneousPoint` 2.1 秒，`Restriction` 2.9 秒，`RealPoint` 8.2 秒，`ComponentTest` 3.3 秒，`PlanePoint` 9.1 秒。单独的 `+Boundary` 根模块生成成功 3.1 秒，同次另一项 `Spectrum` 初版报错后在独立短编译中修复。没有进行全库重建或整套回放。
* 两份独立实开片补强 `SlicePatch` 8.7 秒、`TwelvePatch` 2.0 秒已过。后续另行核验其与第四层直接取集版本的结合。

## 2026-12-12 05:04 UTC

**射影必要递归的维数已在全局复点空间上闭合。** [Global](../output/lean/Boundary/Global.lean) 及其本地递归导入闭包共 75 份 `Boundary` 模块 9,804 行，含 OpenAI 节选 56 行，另三个 GDM 依赖 1,768 行。与 04:56 的 `ComponentTest` 闭包相比增加 568 行。新通过 `Cone` 6.1 秒、`ConeDimension` 1.7 秒、`PointDimension` 6.6 秒、`Global` 6.5 秒。没有启动整库回放。05:03 UTC 的共享 codex1 周余额为 74%。

`GlobalRequired` 的后代选择使用齐次复闭包上全部非零射影点构成的空间，用 Mathlib 的 `irreducibleComponents` 与 `topologicalKrullDim`。证明先在任意共同枢轴图内给出上区间的链长上界，再以仿射素理想链补下界，得到十六维母簇与每步的全局维数。整条链不需要假设任意图之间的维数比较。实部分用满秩标架商拓扑下的实四平面。[射影说明](Projective.md#全局维数)详述。

[审计](../output/lean/audit/Global.txt) 中 `global_failure : ¬ GenericPositive GlobalTest` 没有外部前提。`global_counterexample` 保留任意非空实 Zariski 开集。`global_transfer` 唯一待对接的是未来完整题面在正数据 $(4,10)$ 时蕴含该必要条件。A.2 与放宽定义没有被用于否证。原题完整 P2 和定向仍无 Comparator 声明。

## 2026-12-12 05:06 UTC

实取集的独立加强已通过。[Trace](../output/lean/Boundary/Trace.lean)、[Selection](../output/lean/Boundary/Selection.lean)、[ActualTrace](../output/lean/Boundary/ActualTrace.lean) 和 [Grassmannian](../output/lean/Boundary/Grassmannian.lean) 共 346 行，前三份合计 299 行，末份为 47 行 Tau Ceti 点集比较移植。Lake 用时依次 2.6、6.8、11、2.3 秒。配合已核过的两个实开片模块，[审计原始输出](../output/lean/audit/Trace.txt) 13 项仅三个标准公理。

* `open_two_patches` 在整个正数据邻域内直接证明，按指定的四个素理想逐次做 A.1 取集，同一个第四实内点集有八维与十二维开片且不容许十二维图册。这个结论没有前几层正几何成立的前提。由归一化正性和首八行单位阵同时成立，`TwoPatches` 的两个证据均非空。
* `select_four` 另外证明，这些切割是必须选取的真实分量，只需最初四个父区各有有限符号描述。初始闭性、各层实图册和稠密性都不再作为该引理的前提。没有在这一项里通过量词消去构造所有父区的符号描述。
* `planeEquivGrassmannian` 核对了四平面与 Mathlib 的四维商点集。所用的欧氏拓扑由满秩标架取商。该移植不依赖外部 Tau Ceti 编译产物。

## 2026-12-12 05:13 UTC

[独立 A.2 路线](Normal.md)已核验。新增八个本地模块、586 行。`NegativeSquare` 1.6 秒、`LocalSquare` 3.3 秒、`RealLocalRing` 3.4 秒、`RationalSquare` 4.6 秒、`Pencil` 1.7 秒、`RationalPencil` 1.7 秒、`NonNormal` 5.4 秒、`NormalRecursion` 5.2 秒。至此已过的 `Boundary` 内文件共 93 个、11,339 行，含 OpenAI 节选 56 行和 Tau Ceti 比较 47 行。另有三个 GDM 模块共 1,768 行。此数按各条证明的并集统计，无重复累计。

`open_non_normal` 在同一正数据邻域内证明，指定第四素理想的复坐标环在该中央实点的复局部环不整闭。局部化所用的是取值映射的极大理想。`normal_failure` 在同一 A.1 子区域取法和有限符号要求下，只加实点处整闭性作递归必要条件就足以排除非空实 Zariski 开集。没有要求实流形图册或定向。该分支从来不是 A.1 否证的假设。没有分析改变边界取法或专在正规化上计算的定义。

## 2026-12-12 05:32 UTC

**主入口已改为固定原始坐标的射影必要条件。** [Atlas6](../output/lean/Boundary/Atlas6.lean) 的递归导入闭包含 82 个本地模块 10,462 行及三个 GDM 模块 1,768 行，共 12,230 行。相较 05:04 的全局闭包增加 658 行。整套已编过的 `Boundary/` 文件为 100 个、11,997 行，另有两行根模块和上述三个 GDM 文件。前者包含 56 行 OpenAI 移植和 47 行 Tau Ceti 对照，模块数和行数均未将重叠链重复累计。新增模块用时为 `MinorAction` 2.5 秒、`BasisAction` 6.3 秒、`BasisTransport` 11 秒、`Standard` 15 秒、`OrderedSigns` 3.5 秒、`A1` 11 秒、`Atlas6` 10 秒。单一根模块 14 秒。05:26 UTC 共享 codex1 周余额 64%。

[主审计](../output/lean/audit/Atlas6.txt)通过 36 项。原始有序最大子式、全体非负满秩源、母簇、实点、子对、实内点图册和每一步全局维数均有独立定义。换基是证明步骤。用 [ABL.no_generic_open](../output/lean/audit/Atlas6.txt#L369-L377) 即可对照原题量词，不必为原题另加“每个正矩阵都失败”或“所有基下都满足”的假设。主链没有依赖 A.2 或投影量词消去。可按 [README](../output/lean/README.md) 恢复。完整原题的定向、P2 及官方比较仍未核验。

## 2026-12-12 05:47 UTC

新增四个已构建、已审计的独立模块 570 行。[PluckerEquation](../output/lean/Boundary/PluckerEquation.lean) 13 秒、[ComplexPlane](../output/lean/Boundary/ComplexPlane.lean) 2 秒、[ProjectiveEmbedding](../output/lean/Boundary/ProjectiveEmbedding.lean) 5.5 秒、[Relaxation](../output/lean/Boundary/Relaxation.lean) 4.3 秒。此刻 `Boundary/` 合计 104 个文件、12,567 行，另有两行根模块和 1,768 行 GDM 源码。两轮审计分别 23、8 项，只用三个标准公理。详见[复点对照](Projective.md#复-grassmannian-的外部对照)和[放宽取集比较](TwelvePatch.md#放宽取集规则的比较)。05:47 UTC 共享 codex1 周余额 57%。

下一项是独立消去分量选择中的有限符号前提。发现 Tau Ceti 历史提交 `e0e414ce` 与本机锁定版本完全匹配，已经核对九项依赖、许可证和实际需要的 128 个源码文件。已开始通过 Lake 的 `--no-build` 分段取得上游发布的对应缓存，未发起大型编译。此项的状态与已验的必要条件否证分开。

## 2026-12-12 05:59 UTC

[保秩证明](Product.md) 一般化到任意 $k\le m\le n$，把本题的实区域确认为整个非负源 Grassmannian 在子模线性像映射下的值域。新增 304 行。`ExtendFrame` 2.1 秒、`ProductRank` 7.2 秒、`TreeMap` 2.1 秒，`TotalImage` 以直接单模块命令编过。[17 项审计](../output/lean/audit/TotalImage.txt) 全部通过。当前 `Boundary/` 共 108 个模块、12,871 行，另有两行根模块和三个 GDM 模块。05:59 UTC 共享 codex1 周余额 53%。

独立补强已通过 `Projection.Lift` 和 `Projection.Path` 的增量编译，尚待半代数性以解除 `Selected` 前提。它们不在上述主工程统计内。

## 2026-12-12 06:16 UTC

**四步真实分量的选择已不依赖父区通过任何正几何条件。** [补充入口](../output/projection/README.md) 按原始实平面、射影闭包、不可约分量和全局维数直接量化每条四步链。[Minimal](../output/projection/Projection/Minimal.lean) 的局部导入含八个新增文件 625 行，另有 [Joint](../output/projection/Projection/Joint.lean) 79 行，同一射影第四分量同时有 A.1 障碍与 A.2 局部环失败。未把主工程的公共模块重复计入。05:50 至 06:16 UTC 分别通过单模块编译，06:15 至 06:16 UTC 的三次独立类型和公理查询共 48 项，见[详细结果](Verification.md#不假设任一父区通过的四步)。Tau Ceti 的投影闭包为 128 个源码、27,503 行，均经原版本公开缓存恢复，按已有依赖处理，不计作本端新增。06:08 UTC 共享周余额为 50%。

* `positive_flag` 给出每个正矩阵的射影四步与十二维开片。
* `four_in_every_open` 给出每个非空实 Zariski 开集中的正矩阵及有八维、十二维开片和第三层内外逼近的真实链。`no_open_at_four` 不再需要主证明中从正几何假设取出的有限符号条件。它没有附加前提。
* `joint_in_every_open` 在同一条链中印证独立 A.2 路线。A.1 否证的 `Minimal` 没有导入 `Joint`、`NonNormal` 或放宽定义的比较。纸稿中更强的逐个正矩阵双开片主张没有由此核验。完整带定向和留数的 P2 题面仍受原有 Comparator 空缺所限。

## 2026-12-12 06:24 UTC

顶层稠密性方向和十六维图册已通过。新增三个本地证明文件 246 行。另有 GDM 上游最小移植四份 921 行，[来源与原始 SHA-256](../output/lean/PaperLib/Analysis/ExpPolynomial/ORIGIN)齐备。`Multiplicity` 1.3 秒、`SignBound` 2.2 秒、`Kernel` 1.1 秒、`Gaussian` 1 秒、`Smoothing` 6.2 秒、`FrameCover` 2 秒、`Interior` 6.3 秒。06:17 UTC 共享周余额 47%。[18 项审计](../output/lean/audit/Interior.txt)已逐项对照。继续核验实像闭性和有序 Plücker 标号的齐次符号描述。

## 2026-12-12 06:34 UTC

[初始实区域](Region.md)的所有未定向条件与[仿射四步整链](../output/projection/Projection/Chain.lean)已验。新增主工程三个模块 294 行，其中 98 行来自 OpenAI 的 Option 齐次化文件。其余为子式重排和射影符号转换。`Homogenize` 2.3 秒、`AllLabels` 2.1 秒、`SignCone` 9.3 秒。补充工程新增七个模块 462 行，累计 16 个模块 1,166 行。其直接单模块验收延续至 06:34 UTC。[三轮 50 项审计](Verification.md#初始区域)全部通过。06:29 UTC 共享 codex1 周余额 44%。

* `tree_region` 对所有正 $10\times 8$ 矩阵证明顶层未定向区域要求，区分顶层成功与第四层失败。
* `actual_chain` 对所有正矩阵给出实际选择和各层完整非负面在初始像中的包含。此前用 `Traces` 尚只保证在初始像的闭包中。
* 上游 176 个模块均用官方缓存直接恢复，实际调用的紧性、Hausdorff 性、开商映射、实投影和实拓扑定理都已审计。完整 P2 与定向没有由这一步给出。

## 2026-12-12 06:52 UTC

[每层的实方程、开片和全部实子区的双侧逼近](Flag.md) 已合并到 [FullFlag](../output/projection/Projection/Flag.lean)。新增主工程三个模块 235 行和补充工程七个模块 694 行，共 929 行。主工程 `Boundary/` 已过 117 个文件 13,646 行，另有两行根模块及 GDM 七个文件 2,689 行。补充工程累计 23 个模块 1,860 行。06:34 至 06:51 UTC 按单模块增量构建和验收。主工程 `OrderedClosure` 8.3 秒、`RealEquations` 2 秒、`FaceDensity` 3.7 秒。补充工程为单模块直接编译，未把共享队列等待记作编译。两轮[审计](Verification.md#逐层实方程和边界逼近)共 74 项。06:48 UTC 共享账号周余额 39%。

`Projection.Flag` 的本地递归导入为 131 个模块 16,768 行，含七个 GDM 模块。每个正矩阵有一条四步链，每层都满足 `Region` 中除全实内点图册外的各字段。对开族的终点，图册确实不存在。未另算实半代数维数，未断言前三层都有全局图册。A.1 必要条件已否证。还可将不同尺寸统一表为射影空间中的递归图册条件。

## 2026-12-12 07:03 UTC

[全尺寸射影入口](ProjectiveA1.md) 已验。06:54–07:01 UTC 新增主工程三个模块 348 行、补充工程三个模块 288 行，合计 636 行。含两行根模块在内，主工程 `Boundary` 共有 121 个文件、13,996 行。GDM 七份源码 2,689 行。补充工程累计 26 个模块 2,148 行。`Projection.AllSizes` 实际本地导入闭包为 130 个模块 16,967 行。全部本地依赖的产物时间均晚于当前源码。独立的 [53 项类型与公理审计](Verification.md#全尺寸射影递归) 通过。06:59 UTC 共享 codex1 周余额 36%。

实、复射影空间均改用 Mathlib 原生载体。`no_projective_atlases` 和 `no_projective_recursion` 为不带前提的全尺寸否定。其谓词分别只含图册及递归、未定向区域及递归。两者均未包含 P2 和定向。原题 Comparator 保持只读。下一步在独立模块中处理定向及留数表述。

## 2026-12-12 07:18 UTC

[带定向、P1 和 P2 的坐标化题面](Canonical.md)和[英文说明](../output/projection/CANONICAL.md)已就绪。补充工程净增八个模块 744 行。当前 34 个本地模块共 2,892 行。`Projection.Answer` 包含 138 个本地模块共 17,711 行，其中主工程 105 份 12,842 行，补充工程 26 份 2,180 行，GDM 七份 2,689 行。实际构建过的单元并集还包括[四步实子区](Flag.md)与 A.2 局部环等独立路线。07:14 UTC 共享 codex1 周余额 32%。

[两份新增审计](Verification.md#定向与规范形式候选) 共 52 项通过。`no_canonical_family` 在两种正规性约定下都否定了本地完整坐标候选，无需再提供任何外部蕴涵。未获官方题面比对。仍须由 Owner 核对解释和文献的一致性。继续独立核验方向反转和非空例子。

## 2026-12-12 07:29 UTC

补充工程新增六个单模块、547 行，累计 40 个模块、3,439 行。07:21 至 07:29 UTC 编过且由独立审计重新导入。方向反转的一般归纳、任意实射影点的两种方向和解析拉回共 50 项已验。详见[检验范围](Canonical.md#一致性检验)。07:27 UTC 共享周余额 30%。继续以射影直线检验正维留数约定，与否证主链分离。

## 2026-12-12 07:52 UTC

[射影区间](Interval.md) 的正向检验已完成。补充工程 `Projection/Line/` 新增 17 个模块 1,532 行。07:30 至 07:52 UTC 逐项编过，两个批段分别 896 和 636 行，补充工程累计 57 个模块 4,971 行。初始实区域、A.2、全尺寸否证及例子按工程并集统计，未重复计数。区间的[82 项审计](Verification.md#正维区间)通过。07:46 UTC 共享周余额 26%。完整 P1、P2 的相同定义下，射影直线正区间的递增方向唯一形式为 $dt/t$，两端留数为 $+1,-1$。另一方向形式取负。此例的证明与 #6 的否证相互独立。

## 2026-12-12 08:06 UTC

补充工程新增 [A.1 通用继承证明](Recursion.md)七个模块 676 行，累计 64 个模块 5,647 行。07:58 至 08:05 UTC 逐项编过，[61 项审计](Verification.md#任意射影空间中的-a1-继承)通过。在任意有限维射影空间中，初始的基本几何条件加上每层图册与全部未定向区域递归等价。子区内点生成全复分量，未要求父区有图册。08:04 UTC 共享周余额 23%。继续将这些结论落实到原题同一值域和四个子对上。

## 2026-12-12 08:13 UTC

[完整射影见证](Witness.md)新增四个模块 390 行，补充工程累计 68 个模块 6,037 行。08:07 至 08:11 UTC 编译，08:12 UTC [35 项类型和传递公理](../output/projection/audit/Witness.txt)通过。全尺寸实像有有限齐次符号。在 $(4,10)$，起始 `Region` 及每个分量的基本几何条件、实内点生成、相应维数开片合在同一射影链中。开族上第四层无法取任何单一固定维数的图册。继续核对另一条 A.2 路线如何直接进入候选仿射图坐标环谓词。

## 2026-12-12 08:24 UTC

[原始射影坐标的正规性](ChartRing.md)新增 `Projection/Normal/` 八个模块 818 行，补充工程累计 76 个模块 6,855 行。08:15 至 08:22 UTC 逐一编译，独立进程中 [51 项核验](../output/projection/audit/Normal.txt)通过。原始射影坐标的标准仿射图上，已证第四分量有非空八维相对实开片，整片落在赋值后内点，每一点的复局部环都不整闭。A.1 和通常 A.2 已在同一射影链上分别给出否证。08:14 UTC 共享周余额 21%。继续核对任意尺寸的实际 Grassmannian 对应。

## 2026-12-12 08:33 UTC

补充工程新增六个任意尺寸 [Grassmannian 模块](Grassmannian.md) 618 行，累计 82 个模块 7,473 行。08:26 至 08:32 UTC 增量构建及[60 项核验](../output/projection/audit/Grass.txt)通过。所有尺寸下由 Mathlib 商秩定义的子模、射影点、全实部、值域、连续性和紧性已接通。08:32 UTC 共享周余额 18%。继续检验初始对在一般尺寸下的条件。

## 2026-12-12 08:47 UTC

[初始区域](Initial.md)净增九个模块 971 行，补充工程累计 91 个模块 8,444 行。08:35 至 08:45 UTC 逐一构建，08:46 UTC 通过 [72 项核验](Verification.md#全尺寸初始区域)。对所有合格尺寸的全部正矩阵，实像和初始复簇达到未定向图册、全局复维数与通常正规性要求，且实内点生成整个复簇。08:46 UTC 共享周余额 16%。下一步检验实际初始对的光滑定向。

## 2026-12-12 08:57 UTC

[初始光滑定向](Orientation.md)新增六个模块 730 行，补充工程累计 97 个模块 9,174 行。08:49 至 08:55 UTC 逐一编译，08:56 UTC 通过 [51 项审计](../output/projection/audit/Orientation.txt)。每个正矩阵的整个实像有换基后的共同枢轴，实内点可定向。反例上任一初始定向及有理形式类均不能实现完整本地递归。08:52 UTC 共享周余额 15%。继续核对初始复图上的有理形式商。

## 2026-12-12 09:14 UTC

[有理形式比较](FieldForm.md)新增七个模块 896 行，补充工程累计 104 个模块 10,070 行。08:59 至 09:12 UTC 逐一编译，09:13 UTC 独立运行 [48 项核验](../output/projection/audit/Field.txt)。在初始复 Grassmannian 上，表达式商与真实函数域 Kähler 顶次形式已双向比较。一般奇异后代和内蕴留数仍待核对。09:12 UTC 共享周余额 13%。下一步检查全正矩阵版本与已核验的正数据开族之间的差距。

## 2026-12-12 09:30 UTC

[每个正矩阵的证明](Universal.md)新增 11 个模块 1,082 行，补充工程累计 115 个模块 11,152 行。09:18 至 09:28 UTC 按单队列分段编译，随后独立核对 [53 项类型和公理](../output/projection/audit/Universal.txt)。同一实际四步在每个正矩阵上同时给出双维内点、全片复局部环不整闭、真边界两侧逼近与非负源。原先的样本邻域限制在本批已解除。09:26 UTC 共享周余额 11%。继续整合全量词与初始条件。

## 2026-12-12 09:37 UTC

在 `790cd01` 后新增 [Projection.lean](../output/projection/Projection.lean) 96 行。单项编译和 [25 项终验](../output/projection/audit/Final.txt#L418-L521)均通过。最终构建范围、36 份保存报告的静态核对、版本与依赖见[合并终验](Verification.md#合并终验)。[双语交付](Result.md)给出原量词、真实子空间像、初始方向与剩余数学判断。09:32 UTC 收到本轮收尾指令，依指令结束于此节点。共享额度不作本项成本估算。
