# 核验口径

本轮最新结果见[合并终验](#合并终验)。各阶段的实际输出、依赖与限制按时间保留。

## 工程

* 锁定版本在 [lean-toolchain](../output/lean/lean-toolchain)、[清单](../output/lean/lake-manifest.json) 和 [来源记录](../output/lean/DEPENDENCY.md)。只使用数学库与随工程保存的证明。源码没有导入 Atlas 的挑战文件。私有题面仓库只提供版本、说明及状态。
* [Kernel.lean](../output/lean/audit/Kernel.lean) 用独立进程导入第一组通过的模块。它列出实际声明和所用定义，逐项运行 `#print axioms`。该检查与重新构建全部模块、独立检查器回放及 Comparator 比对的含义不同。
* [Comparator #6](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/problem/0006-tree-amplituhedron-positive-geometry/status.toml) 的 `formalization` 为 `Blocked`，没有可比对的官方声明，未运行原题 Comparator。未改动共享题面仓。为本单元的必要条件自制一个挑战文件也不能改变这项结论。
* [输入](../input/README.md) 的八份快照用 `shasum -a 256 -c SHA256SUMS` 校验通过。文献权限和代码许可分开记录。基础工程中实际使用的移植均按锁定版本编译，是否依赖额外公理由实际打印记录决定。

## 资源

2026-12-12 03:50 UTC 以前，依当时的指令经 `analysis.lock` 执行。切换时，唯一仍在运行的旧命令为 `Reflection` 与 `CoreLimit` 的单线程增量构建。该命令已自然结束。此后所有子代理停止独立排队，仅由主端做与交付直接相关的短核验。每次取得单队列执行权只做一项命令，结束时释放。当前前缀如下。

```sh
/usr/bin/lockf -k $HOME/Project/Research/research-task/.state/lock/lean.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1
```

在 `output/lean/` 执行 [检查脚本](check) 已含这个前缀。脚本仅用于本机的共享资源约束。恢复到其它机器时，使用工程自带的 Lake 配置和单线程环境即可。当前没有启动未获安排的大构建或全套重放。

## 上游核对

在 [本机复核](../input/amplituhedron-update.md) 的基础上检查 OpenAI、Anthropic、Google DeepMind 及专业工程。项目匹配须核到源码、前提和传递公理。未检出的等价结果不据此宣称不存在。

| 工程 | 实际核对与处理 |
| --- | --- |
| [OpenAI 231fff3d](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/SpanningForest/CauchyBinet.lean) | 节选交换环上的有限 Cauchy–Binet，导入数学库，无挑战占位。见 [Bracket](Bracket.md)。 |
| [GDM 6fbdced1](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam/KuhnParity.lean) | 裁剪三份球面证明，用小球限制、反足差归一化推出降维单射不可能。另适配实分式法则。见 [Dimension](Dimension.md) 和 [Rational](Rational.md)。 |
| [Anthropic 6bb031d7](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) | 核对公开文件树，未检出递归正几何、四叶支撑或适用的拓扑降维代码。未导入。 |
| [YonedaAI 82a8e3c4](https://github.com/YonedaAI/math-qg-representation-library/blob/82a8e3c499d3fef0b470e928b143f082cd99aa1b/lean/QGRep/Topics/PositiveGeometries.lean) | 一维区间和整数端点之留数可加性只处理分割。分解树的附加主张留有占位。没有本题奇异复分量递归，未导入。 |
| [TauCeti d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Grassmannian) | 研究商拓扑和图嵌入时作了对照。独立移植草稿附许可，主证明的仿射矩阵图不依赖它。见 [Basis](Basis.md)。 |
| Mathlib | 直接复用有序集、素理想、零点集、矩阵秩和行列式、拓扑与解析恒等原理。见 [Dependency](../output/lean/DEPENDENCY.md)。 |

核验只说明实际导入路径中的声明。上游仓库整体、机器上其它工作及配额总降幅都不能归入本项。

## 首次合并验收

2026-12-12 04:31 UTC，工作目录 `output/lean`，执行 `../../work/check lake env lean audit/Kernel.lean`，返回码 0。[原始输出](../output/lean/audit/Kernel.txt)共 1,229 行，无错误和警告。核对了 136 个不同的 `#print axioms` 对象，每个均只有 `propext`、`Classical.choice` 和 `Quot.sound`。包含两份移植所用的核心定理。采用显式应用 `@声明名` 打印类型，并打开全名和宇宙层级选项。以下为人工复核入口，行号对应这一份原始输出。

| 行 | 结论和保留的条件 |
| --- | --- |
| 1–57、950 附近 | 外部正性、源标架、实 Zariski 开集、实内点、边界、诱导区域、分量、递归与图测试的定义。 |
| 982–984 | 对任意有限指标集、有理双向窗口和任意冻结子集，计算切片复闭包的余高度。 |
| 1044–1049 | `FourStep.descend_four` 明确保留 `Orthant` 与 `Required 16`，推出按实际边界取分量的链和 `Required 12`。 |
| 1077–1098 | `bothData_rectangle` 和 `meets_bothData` 无上层递归前提，给出原始外部矩阵与两块平面参数开集的共同选择。此处只证明了两块参数图及有效性谓词。 |
| 1147–1152 | `rowFamily_good` 需要正性、归一化首八行、严格核心和四个开口非负。 |
| 1206 起 | `not_required_of_rowEquations` 保留子实簇成员、有效秩图、全体附近实点上的秩方程、附近中央点属于父区真实边界等条件。 |

这份验收覆盖第一批引理，未导入拟议的主结论文件。[主定理查询](../output/lean/audit/Result.lean) 仍需独立通过。检查器运行在此版 Lean 进程内，不含独立外部内核回放。

## 仿射主定理

04:45 UTC，[审计源码](../output/lean/audit/Result.lean) 导入已编过的 `Boundary.Main`，执行 `../../work/check lake env lean audit/Result.lean`，返回 0。[输出](../output/lean/audit/Result.txt) 共 662 行，49 个不同的传递公理清单均为 `[propext, Classical.choice, Quot.sound]`，无警告或错误。前一条构建命令为 `../../work/check lake build Boundary.Main`，仅两份新模块 `Defect` 和 `Main`。Lake 同时重报过往的导入风格警告，均未当作新的构建量。

| 原始输出行号 | 复核内容 |
| --- | --- |
| 1–109 | 完整矩阵量词、图像、欧氏相对内点、诱导区域、极小素分量、有限符号、图册与必要条件的定义。递归方程在 [Affine](../output/lean/Boundary/Affine.lean) 中。 |
| 591–619 | 第四层实内点的八维开片，以及由两个图邻域推出 `¬ Required 16`。 |
| 629–646 | 归一化图的必要递归与原始矩阵邻域的无条件结论。 |
| 647–654 | 每个非空实 Zariski 开集都有反例，固定尺寸和全部尺寸的必要条件均失败。 |
| 655–662 | `transfer` 明确保留从外部完整谓词推出图内必要条件的前提。 |

`generic_failure` 的传递依赖包括由 GDM 球面障碍导出的维数定理和由 OpenAI Cauchy–Binet 导出的物理括号展开。源码中没有使用额外公理、`sorry`、`native_decide` 或挑战题占位。这里仅报告实际 Lean 验收，不用手写比较题面代替原题 Comparator。

## 射影分量与实点

04:56 UTC，执行 `../../work/check lake env lean audit/Projective.lean`，返回 0。[原始输出](../output/lean/audit/Projective.txt)共 477 行。[查询文件](../output/lean/audit/Projective.lean)包含两条按定义归约证明的递归方程，便于检查图上与平面上的后继情形。42 个传递公理清单均只有三个标准公理。第 220 行起把极小素理想换为素谱不可约分量，第 315 行起核验真实平面的图嵌入，第 380 行起核验射影点的不可约分量，第 428 行起核验全体实比值点，第 448 行起核验递归限制，第 466–477 行是开族与一般传递结论。此轮的 `HasDimension` 仍是图维数见证。完整版的原题陈述依旧没有 Comparator 声明。

部分增量构建日志在锁包裹的 Lake 命令以外过滤了重复的旧式导入警告，以控制缓存占用。所有 `audit/*.txt` 均由实际 Lean 命令直接输出，未经过滤。

## 全局维数

05:04 UTC，`../../work/check lake build Boundary.Global`、`../../work/check lake env lean audit/Global.lean` 分别返回 0。[查询](../output/lean/audit/Global.lean)和[原始输出](../output/lean/audit/Global.txt)共记录 22 项传递公理结果，均为三个标准公理。输出共 334 行。第 213–246 行检查定义，第 265–317 行逐项核对全局维数及限制，第 318–334 行检查开族、固定尺寸失败和带明确蕴涵前提的传递定理。完整引理到原稿的映射见 [Projective](Projective.md)。

## 两个实开片

05:06 UTC，`../../work/check lake env lean audit/Trace.lean` 返回 0。[163 行原始输出](../output/lean/audit/Trace.txt) 的 13 条声明只有三个标准公理。第 58–64 行是 `TwoPatches` 的精确定义，第 65–69 行核验第三方 Grassmannian 比较，第 76 行起列出分量选择的四个符号前提，第 140–163 行是边界可达和同一实内点集的两种局部维数。相比仅禁止十二维图册的否证，这里也正面构造了一个十二维开片。

## 正规性独立路线

05:13 UTC，执行 `../../work/check lake env lean audit/Normal.lean`，返回 0。[原始输出](../output/lean/audit/Normal.txt) 162 行、21 项公理清单均只出现三个标准公理。第 16 行起为实际局部化，第 126–142 行为抽象生成片、指定第四复面与共同正数据邻域上的局部环失败，第 143–162 行为采用通常正规性约定后的独立递归结论。参见[局部环计算](Normal.md)。

## 固定坐标的 A.1 与 P1

05:26 UTC，实际命令 `../../work/check lake env lean audit/Atlas6.lean` 返回 0。[原始输出](../output/lean/audit/Atlas6.txt) 382 行，36 个查询逐一匹配 [Lean 源码](../output/lean/audit/Atlas6.lean)。每条均仅有 `propext`、`Classical.choice`、`Quot.sound`，无错误或警告。第 1–152 行检查矩阵、实 Zariski 开集、全尺寸量词、实平面、齐次符号条件和复射影点。第 153–225 行为相对内点、相对闭包、实际边界、子对、全局维数和原始行空间像。后继与零维方程由定义归约验证。第 345–377 行依次是样本附近失败、样本、欧氏开族、每个非空实 Zariski 开集上的反例和无额外前提的否定。第 378–382 行是仍需外部完整定义给出蕴涵的传递定理。

05:31 UTC，单一根模块 `../../work/check lake build +Boundary` 返回 0。仅根模块是新构建，Lake 显示 14 秒。旧依赖的警告记录经 Lake 重报，包括传统导入风格与弃用名称提示。为避免新记录重复增长，[Lake 配置](../output/lean/lakefile.toml) 启用 `allowNonModules` 以接受传统导入语法，未更改 Lean 内核或证明选项。未经筛选的各项审计仍保留在 `audit/*.txt`。

05:31 UTC，再次只读比较共享仓 `7ef5dba19eafb45ca622c236980032d7e76ab6a7` 与原固定版本。#6 所在目录、Lean 工具链和依赖清单均无差异，依然没有官方 Lean 声明可供比对。

## 射影载体和放宽取集

05:42 UTC，`../../work/check lake env lean audit/Embedding.lean` 返回 0。[原始输出](../output/lean/audit/Embedding.txt) 173 行，23 项公理清单。已证明齐次像的整数方程、Mathlib 四平面载体、任意齐次闭集的射影闭嵌入。所用射影空间的拓扑由多项式主开集定义。

05:47 UTC，`../../work/check lake env lean audit/Relaxation.lean` 返回 0。[原始输出](../output/lean/audit/Relaxation.txt) 91 行、8 项公理清单。只改动第四步，先以流形子集过滤再闭包，导致非空真子集。两轮均逐项核对名称和类型，无警告或错误，只有三个标准公理。

## 全体源平面

05:59 UTC，`../../work/check lake env lean audit/TotalImage.lean` 返回 0。[输出](../output/lean/audit/TotalImage.txt) 138 行，17 项公理清单全部匹配，仅三个标准公理。拓展、一般保秩和映射主体通过 Lake 增量构建。最后的单模块 `TotalImage` 直接调用 `../../work/check lake env lean -DautoImplicit=false -o .lake/build/lib/lean/Boundary/TotalImage.olean Boundary/TotalImage.lean` 编译，通过后由审计进程导入。这样可以避免再读一批早期 Lake 追踪文件中重复记录的导入风格警告。没有对已编译文件或追踪文件作手工修改。

## 不假设任一父区通过的四步

工作目录仍为 `output/lean`。独立 [projection](../output/projection/) 工程的 `lake -d ../projection env` 使用现有 Mathlib 与本单元缓存中的 Tau Ceti。为避免早期 Lake 追踪文件重复输出数百 MB 的导入风格提示，逐个模块直接运行该环境中的 `lean -DautoImplicit=false -R <包根> -o <包根>/.lake/build/lib/lean/Projection/<模块>.olean <包根>/Projection/<模块>.lean`。只向审计进程导入已编过的模块。每次由 [check](check) 进入低优先级单队列，未重建大库，未在一个命令里打包多轮验收。以下查询统一为 `lake -d ../projection env lean -R <包根> <包根>/audit/<名称>.lean`。每条均返回 0，无错误和警告，按声明名逐项比对，只出现 `propext`、`Classical.choice` 与 `Quot.sound`。

| 时间 UTC | 记录 | 项数 | 核验范围 |
| --- | --- | ---: | --- |
| 06:15 | [Image](../output/projection/audit/Image.txt) 158 行 | 19 | 实数消元实例、闭包、有限符号、所有非负源的精确公式及四个实际仿射分量。 |
| 06:15 | [Four](../output/projection/audit/Four.txt) 279 行 | 23 | 固定母簇上的全部四个子对，第三层实际内外逼近、同一第四内点集的两种维数及最小流形要求的否证。 |
| 06:16 | [Joint](../output/projection/audit/Joint.txt) 124 行 | 6 | **同一条链**第四个分量的实内点障碍及特定实点处的复局部环不整闭。 |

[Four 第 60–124 行](../output/projection/audit/Four.txt#L60-L124)可直接复核 `Step`、`Obstruction`、`FourCuts`、`HasFlag` 和 `ManifoldAtFour`。后者仅要求每条按 A.1 取出的四步链在终点容许与复维数一致的欧氏图册。它不含有限符号、初始闭性、原题先前各层成立、正规性或微分形式的假设。第 243–244 行的 `positive_flag` 覆盖每个正矩阵。第 250–262 行的双开片障碍只覆盖一个欧氏开族及其与每个非空实 Zariski 开集的交。第 263–279 行从完整区域必要递归推出该单一图册条件，形式化其否定，并精确展示从外部完整谓词传递所需的前提。

## 顶层内点、稠密性和实图册

06:24 UTC，`../../work/check lake env lean audit/Interior.lean` 返回 0。[原始输出](../output/lean/audit/Interior.txt) 101 行、18 条类型与公理查询均通过，仅三个标准公理。GDM 指数核行列式正性、Gaussian 平滑和极限都由本机在当前锁定版本编过。随后证明严格正源映入顶层内点、任意非负源都可由严格源逼近、全部实点有十六维图册。此报告只给出实像包含于内点闭包的方向。闭性还要单独核验。

## 初始区域

06:29 到 06:34 UTC，补充工程分别执行 [Ordered](../output/projection/audit/Ordered.lean)、[Continuous](../output/projection/audit/Continuous.lean) 和 [Region](../output/projection/audit/Region.lean)，命令与上面的补充工程单项验收一致。三条命令均返回 0，无诊断。查询分别为 17、25、8 项，输出分别 181、92、122 行。每一项只出现三个标准公理。参见[顶层区域](Region.md)。

本机从[官方版本索引](https://cache.taucetiproject.org/revisions/TauCetiProject/TauCeti/tc/leanprover--lean4---v4.37.0-rc1/e0e414ce57522ba17560057ad0d7f2edab91bf0c.jsonl)读取匹配提交的输入到归档映射。该索引 SHA-256 为 `cbedbedc11535d053541dc2aadebf832f68e3d676f8163fbe451d88ec6ce6e74`。本单元隔离的 Lake 缓存以 `cache add` 登记映射，全部恢复命令以 `--no-build` 运行。低优先级队列每次只取一或两个所需依赖。日志有 176 次 Tau Ceti `Fetched`，没有 `Built`。未对上游工程发起编译。原始依赖源由[固定提交](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c)按需读取，九个 Mathlib 及传递包与主清单逐一比对通过。

[上游核查表](../output/projection/audit/Upstream.tsv)列出 176 个模块、41,872 行上游文件及各自 SHA-256、Lake 的输入散列、归档名与实取归档 SHA-256、输出 `olean` 散列。输入散列从 Lake 的 `.trace` 读取，在上述官方映射中逐一取到归档名。每项输出散列与本机 `.olean.hash` 对应，文件均在。这里使用发行缓存和 Lean 内的传递公理查询，没有进行外部内核重放。

## 逐层实方程和边界逼近

06:48 UTC 的 [Descendant](../output/projection/audit/Descendant.txt) 共 317 行、52 项。06:51 UTC 的 [Flag](../output/projection/audit/Flag.txt) 共 282 行、22 项。两次都在独立进程按补充工程方式导入增量编过的模块，核验完整类型及 `#print axioms`。返回码均为 0，无诊断，声明名称按顺序全匹配，74 项均只列 `propext`、`Classical.choice`、`Quot.sound`。首次编译 `Flag` 时局部不可约的 `Positive` 不能直接用作逐项量词。只在应用处展开它，保留原定理类型，重核通过。[最后 12 行](../output/projection/audit/Flag.txt#L271-L282) 直接写出各子式上的条件。

06:49 UTC，再次只读比较 Comparator `1c4585fa33eaed3cd1955143309871a7c79c22c9` 和锁定版本。#6、工具链和依赖清单均未改变。没有官方完整题面可进行 Comparator 比对。

## 全尺寸射影递归

07:01 UTC，补充工程 [AllSizes 审计](../output/projection/audit/AllSizes.lean) 在独立进程返回 0。保存的[原始输出](../output/projection/audit/AllSizes.txt)为 455 行，53 个完整类型与传递公理逐项匹配，无诊断，全部仅用标准三个公理。特别是 [426–455 行](../output/projection/audit/AllSizes.txt#L426-L455) 两个全称量词的否定均无外部前提。审计中用 `rfl` 与 `Iff.rfl` 检查闭包的拓扑、子空间内点、分量和递归方程。所用六个新增模块均已直接单独编过，未重放整套依赖。

## 定向与规范形式候选

07:08 至 07:18 UTC，补充工程八个新模块分别单次编译通过。两轮新的独立进程核验，命令沿用前节单项方式，都返回 0，未见警告、错误或补入的公理。

* [Form](../output/projection/audit/Form.txt) 689 行，28 项。`face_last` 只列 `propext`，其余 27 项只列标准三个公理。前 514 行包含实际导入的 Tau Ceti 定向结构、光滑及解析图、诱导定向、商形式、正则性和留数的定义。
* [Answer](../output/projection/audit/Answer.txt) 375 行，24 项均只用标准三个公理。第 85–176 行列出区域和 P2 约束，第 186–202 行用定义归约核查零维和后继式，第 213–281 行给出每个真实除子上的递归、遗忘蕴涵、唯一性、一般点极点和定向末端值。第 315–375 行是两种正规性约定和原始全部尺寸量词的结论。
* 已在同一固定版本的公开缓存恢复另十个 Tau Ceti 模块，共 3,055 行。五个分段以 `--no-build` 运行，每次两项，均为 `Fetched`。现在[上游核查表](../output/projection/audit/Upstream.tsv)共 186 项、44,927 行，含定向。已比较输入散列、归档和输出及来源。无本机大型重编或外部重放。

## 方向反转与点例

07:23、07:27、07:29 UTC，按补充工程逐项方式核验 [Reversal](../output/projection/audit/Reversal.txt) 95 行 17 项、[Point](../output/projection/audit/Point.txt) 150 行 24 项、[Analytic](../output/projection/audit/Analytic.txt) 77 行 9 项。三次均退出 0，无诊断。每项完整名称依次匹配，传递公理均为标准三个。

## 正维区间

07:41 与 07:52 UTC，在补充工程独立进程中运行 [Line](../output/projection/audit/Line.lean) 和 [Interval](../output/projection/audit/Interval.lean)。[第一份输出](../output/projection/audit/Line.txt) 264 行 48 项，包括射影图、实区间、两端实际分量、极点、留数、复维数与正规性。[第二份](../output/projection/audit/Interval.txt) 255 行 34 项，包含上游诱导方向、Liouville 定理、全部半空间图上的符号、两端子形式、穿孔稠密性、拼接、唯一性以及正反两种方向的规范形式。均返回 0，无诊断。82 项都精确匹配且只列标准三个公理。

## 任意射影空间中的 A.1 继承

[Recursion](../output/projection/audit/Recursion.lean) 独立导入七个已逐项编译的新模块，逐项 [61 个类型及传递公理](../output/projection/audit/Recursion.txt)。所有结果仅含 `propext`、`Classical.choice`、`Quot.sound`。无警告或缺项。请对读[一般继承的条件](Recursion.md)和[精确等价](../output/projection/audit/Recursion.txt#L357-L364)。这里的初始 `Geometry false` 不带图册、定向、正规性和 P2，等式左边为未定向的区域递归。

## 射影反例

[Witness](../output/projection/audit/Witness.lean) 在新进程中导入四个新模块。已核对[35 项类型和传递公理](../output/projection/audit/Witness.txt)，含 `TauCeti.IsSemialgebraic.image_eval` 的实际前提和所用 GDM 推论。每一项都只依赖 `propext`、`Classical.choice`、`Quot.sound`。无诊断。[正文](Witness.md)标明任意尺寸、固定尺寸全正矩阵和固定尺寸正数据开族三者的范围。

## 标准图与局部环

[Normal](../output/projection/audit/Normal.lean) 经单独进程核对[51 项类型和公理](../output/projection/audit/Normal.txt)。全部仅有 `propext`、`Classical.choice`、`Quot.sound`。无诊断。[联合结论](../output/projection/audit/Normal.txt#L421-L462)和[变换过程](ChartRing.md)使用的环恰好是 `Canonical.Normal` 检验的复标准仿射图坐标环。

## Mathlib Grassmannian

[Grass](../output/projection/audit/Grass.lean) 以独立进程核对[60 项类型和传递公理](../output/projection/audit/Grass.txt)。无诊断，全部仅含 `propext`、`Classical.choice`、`Quot.sound`。含五项上游声明，两个全尺寸否证见[328 至 364 行](../output/projection/audit/Grass.txt#L328-L364)。[文献对应](Grassmannian.md)说明商秩、实部、子空间映射与通常 Plücker 坐标。

## 全尺寸初始区域

[Initial](../output/projection/audit/Initial.lean) 的 [72 项审计](../output/projection/audit/Initial.txt)均已核对。`Chart.frame_pivot` 与 `Chart.frame_free` 只用 `propext`、`Quot.sound`，其余 70 项还用 `Classical.choice`。无诊断。复点空间的拓扑参数另用 `pp.explicit` 打印。初次合并时有两个同名的自动生成局部拓扑实例，已经给标架和初始对所在模块的局部实例显式命名，并在重编依赖后重新导入。详见[上游与数学对应](Initial.md)。

## 初始定向

[Orientation](../output/projection/audit/Orientation.lean) 对六个模块执行 [51 项审计](../output/projection/audit/Orientation.txt)。每项均只含 `propext`、`Classical.choice` 和 `Quot.sound`，无诊断。共同枢轴、开嵌入、浸入、光滑定向及[所有定向下的否定](../output/projection/audit/Orientation.txt#L426-L465)已在同一导入环境中核对。见[逐步对应](Orientation.md)。

## 初始复簇上的有理形式

[Field](../output/projection/audit/Field.lean) 的 [406 行实测输出](../output/projection/audit/Field.txt)核对了 48 个不同的名称、类型和传递公理，包括 6 项上游声明。均仅含标准三个公理，无诊断。[说明](FieldForm.md)逐项区分函数域、图上的有效域、商和比较双射。

## 每个正矩阵

[Universal](../output/projection/audit/Universal.lean) 导入两侧参数和实际递归的最终合并模块。09:28 UTC 独立进程退出 0。[实测输出](../output/projection/audit/Universal.txt) 513 行，53 项逐个匹配，均仅含 `propext`、`Classical.choice`、`Quot.sound`，无诊断。第 488–513 行直接量化 $10\times 8$ 实矩阵的每个有序最大子式。[公式与映射](Universal.md)另列出两种负号的不同用途。

## 合并终验

2026-12-12 09:33 至 09:35 UTC，工作目录 `output/lean/`。在指定的 `research-task/.state/lock/lean.lock` 单队列下先单独编译 [Projection.lean](../output/projection/Projection.lean)，再释放锁重排，使用单独的 Lean 进程运行 [Final.lean](../output/projection/audit/Final.lean)。两项均返回 0，无诊断。复用前面逐模块生成的对象和已核验的依赖缓存。两个进程的 Lake 项目目录均为 `../projection`。本地设置的 `LAKE_CACHE_DIR` 与 `LAKE_CONFIG` 仅用于复用缓存。Lean 的根目录指向该补充工程，编译带 `-DautoImplicit=false`，独立复现见 [Restoration](../output/projection/README.md#restoration)。

* [521 行终验](../output/projection/audit/Final.txt)共 25 次 `#check @声明` 和 `#print axioms 声明` 配对。名称与顺序逐项一致，全部只出现 `propext`、`Classical.choice`、`Quot.sound`。打印时开启全名、宇宙及函数和依赖乘积的绑定类型。省略证明项。
* [第 418–443 行](../output/projection/audit/Final.txt#L418-L443)量化任意正的 $10\times8$ 矩阵。存在的对象是带四次实际选择及赋值的 `Boundary.Projective.Flag Z`。非负源、相对边界和两侧闭包均绑定在这条链上。
* [第 444–481 行](../output/projection/audit/Final.txt#L444-L481)给出正数据开性、样本、每个候选开集中的反例、任意尺寸的子模映射与初始定向，以及每个反例矩阵在两种正规性读法下对一切方向和形式类的失败。
* [第 482–521 行](../output/projection/audit/Final.txt#L482-L521)直接否定两个全尺寸声明。前者只使用普通实内点的递归图册。后者为[原文对读用的本地候选](Result.md#仍须数学审阅的界面)，没有外加蕴涵或反例假设。
* 静态核对八份输入的 SHA-256、两份 `lean-toolchain` 及 Lake 清单。均为 Lean `v4.37.0-rc1`，基础工程的 9 个 Git 包与补充工程中的相同，mathlib 为 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。补充工程另有 Tau Ceti `e0e414ce57522ba17560057ad0d7f2edab91bf0c` 和相对依赖 `../lean`。核对目录下的 36 份已存审计输出，共 1,250 条传递公理记录，1,215 个不同声明。早期 `Kernel.lean` 中 23 个短名按 `open Boundary.Affine` 与 `open Boundary.Reach` 补全，其余直接逐名匹配。所有公理集合都包含在上述三项内。这个汇总读取已有日志，没有重放历史检查。
* 正式库合计 244 个模块、27,933 物理行。`Boundary` 含根文件 121 个、13,996 行，`PaperLib` 7 个、2,689 行，`Projection` 含合并入口 116 个、11,248 行。单独列出的移植为 PaperLib 全部和基础工程中 56、98、47 行的三个适配文件。扣除这些整文件计 25,043 行，含注释和空行，不含审计、文稿、缓存或历史草稿。所有正式模块都存在晚于源码的本机编译对象。按本地导入关系，合并入口覆盖 238 个模块 27,509 行，其内未发现直接依赖的对象比导入者新。单独编过的其余六项是 `Boundary`、`Boundary.Grassmannian`、`Boundary.Main`、`Boundary.NormalRecursion`、`Boundary.Relaxation` 和 `Boundary.Spectrum`。
* 只读复核共享 Comparator 当前提交 `1c4585fa33eaed3cd1955143309871a7c79c22c9`。#6 目录、Lean 工具链及依赖清单相对输入固定版 `e9f369ec3c7d63978e6af2a16a0481c44c794d27` 无差异。[状态](../input/README.md#题面与定义)仍是 `Blocked`，不存在适用的官方比对。未修改共享题面、未运行 Comparator、未在新机器做无缓存全编或独立内核重放。
