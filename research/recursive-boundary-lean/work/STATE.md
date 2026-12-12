# 进度

以 [ENTRY](../ENTRY.md) 和 [输入](../input/README.md) 为准。2026-12-12 03:10 UTC 启动。固定的 `four-wall.tex` 与缓存提交 `6e83ecdb` 一致。共享 Comparator #6 仍是 `Blocked`，没有官方 Lean 声明可供比对。

## 2026-12-12 03:48 UTC

已过的最大导入范围截至本节时间为 [output/lean/Boundary](../output/lean/Boundary/) 中 35 个独立模块、4,180 行，其中 OpenAI 的 Cauchy–Binet 节选 56 行。另有 [PaperLib](../output/lean/PaperLib/Topology/BorsukUlam/ORIGIN) 最小裁剪移植 1,768 行。按物理源码行计数，含注释和空行，未把草稿、审计输出、依赖缓存和原始文献算入。这是提交到 `92d79b9` 的范围，后续工作树可能另有尚未核验的源码。

* [Generic](../output/lean/Boundary/Generic.lean)、[Sample](../output/lean/Boundary/Sample.lean) 与 [Normalize](../output/lean/Boundary/Normalize.lean) 已过。样本的全部最大子式、正数据欧氏开性、实 Zariski 开集与欧氏邻域相交、首八行归一化与连续性分别落实。
* [Bracket](../output/lean/Boundary/Bracket.lean)、[Witness](../output/lean/Boundary/Witness.lean)、[ParameterOpen](../output/lean/Boundary/ParameterOpen.lean) 给出所有源的必要符号、严格参数上的实际非负源、相邻变换和四个见证子式、独立行参数的反解。尚须对接到目标行空间上的局部象限。
* [Affine](../output/lean/Boundary/Affine.lean) 实现仿射实内点、复消失理想、极小素分量、Krull 余高度与 P1 必要递归。[Sign](Sign.md)、[Rational](Rational.md) 与 [Continuation](../output/lean/Boundary/Continuation.lean) 已给出半代数边界的严格包含、分量判据、实开片的复消失理想延拓与素性。具体四层仍待核验。
* [Reach](Reach.md)、[ClosedLeaf](../output/lean/Boundary/ClosedLeaf.lean)、[Transversal](../output/lean/Boundary/Transversal.lean)、[Central](../output/lean/Boundary/Central.lean) 和 [LocalDimension](../output/lean/Boundary/LocalDimension.lean) 已分别给出开口和闭口两片投影像、负判别式与实秩障碍、线性坐标延拓及实流形的维数冲突。实际上一层边界和第四层实点方程还要接通。

### 核验方式

工作目录为 `output/lean/`。本机使用与题面仓一致的 Lean 4.37.0-rc1 和 Mathlib 31ce06ea，借助本地 Lake overrides。执行 `../../work/check lake build Boundary.<Module>` 时，检查脚本先防止同端重复提交，再对实际命令加锁。一次只核一至两个增量模块。共享队列等待时间与 Lake 单模块耗时分开，codex1 消耗来自所有并发工作。首批 Basic 为 8.2 秒。原版 GraphMap 因内核约化阻塞约 574 秒，核实进程与无新增输出后按协调端授权仅发 SIGTERM 给该 Lean 子进程，保留[原稿](../draft/inverse/GraphMap-original.lean)。锁正常释放。后续改用抽象维数与显式复合参数。

### 续接

[主入口](../output/lean/Boundary/Main.lean) 在目标链全部编过以前只代表拟检验的陈述。依赖顺序是 `Flag → Orthant → FourStep`、`PivotTest → RowFamily → PhysicalChart`、`CoreLimit → ReachLimit → CenterChart`、`Extension → LeafRow` 和 `Reflection → Opposite`。最后由 `Defect` 合并，再用 `Necessary`、`AtlasChart` 回到原始矩阵量词。检查每项的实际构建与传递公理，勿根据草稿宣称已证。A.2 正规性仅作独立路线，P2 有理形式和完整定向尚未写成 Lean 定义。
