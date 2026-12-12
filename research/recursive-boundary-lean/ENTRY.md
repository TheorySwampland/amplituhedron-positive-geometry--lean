# Lean 形式化

## 任务

### 形式化目标

形式化 [Atlas #6 原题](input/06-tree-amplituhedron-positive-geometry.md)的否证候选。原题对每组 $k\geq 1$、$n\geq k+4$ 要求存在非空实 Zariski 开集，使其中每个有序最大子式为正的外部矩阵都给出 Arkani-Hamed–Bai–Lam（ABL）§2.1 和附录 A 意义下的正几何。完整题面含定向、逐层边界、唯一非零有理顶次形式与留数条件。

主目标是严谨形式化足以否定原题的必要条件及其反例，尽可能解除完整题面阻塞，表述力允许时闭合整条否证链。候选取 $(k,n)=(4,10)$。区分 A.1 在整个实点集内的相对内点与流形维数要求、A.2 通常采用的复正规性假设，以及改变取内点或边界规则后的放宽定义。说明每项结论与 P1 递归、正数据开性、真实可达边界及维数的关系。

### 核验入口

[射影区间](work/Interval.md)在同一带定向定义下给出独立正例，含诱导端点、一般坐标中的留数及规范形式唯一性。

[带定向和 P2 的本地候选](work/Canonical.md)、[英文说明](output/projection/CANONICAL.md)与[实际全尺寸否定](output/projection/audit/Answer.txt#L315-L375)已通过 Lean 核验。共享 Comparator 没有官方完整题面。判断坐标定义与原文的对应时，请一并核对取集、方向、解析坐标和内蕴有理形式的范围说明。

[全尺寸射影递归](work/ProjectiveA1.md)与[实测最终类型](output/projection/audit/AllSizes.txt#L426-L455)直接采用 Mathlib 实、复射影空间。一条否定未定向的递归区域要求，另一条只要求图册并使用非负源平面的完整值域。

[四层实子区](work/Flag.md)和[实测类型](output/projection/audit/Flag.txt#L172-L282)给出每个正矩阵上的真实链、各层实方程、射影半代数性及边界两侧的逼近。双维开片的结论用正数据开族。

[实际四步的最小流形要求](output/projection/Projection/Minimal.lean)及[实测结果](output/projection/audit/Four.txt#L243-L279)直接排除了原题的非空实 Zariski 开集，不需要预先假设父区满足正几何公理。另见[独立恢复](output/projection/README.md)和[同一分量的 A.2 证据](output/projection/audit/Joint.txt)。

[固定坐标的必要递归否证](output/lean/Boundary/Atlas6.lean) 与[实测类型和传递公理](output/lean/audit/Atlas6.txt#L345-L382)是主交付。另见[恢复命令](output/lean/README.md)、[与 ABL 原文的对应](work/Correspondence.md)、[全局分量及维数](work/Projective.md)和[单独的 A.2 结论](work/Normal.md)。完整带定向与留数的原题没有官方 Lean 声明。

### 已有材料

* [输入与版本](input/README.md)列出原题、ABL 版本、候选证明、自足稿和复核记录。按此核对原始量词和定义。
* [共享 Comparator 的题面说明](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/problem/0006-tree-amplituhedron-positive-geometry/statement.md)标为 `Blocked`，没有可核验的完整原题声明。保持题面只读。
* 接续时先读 `work/STATE.md`，核对 `output/lean/` 的源码、构建范围和未提交结果。

### 资源和权限

* 只写本单元 `Topic/amplituhedron-positive-geometry/research/recursive-boundary-lean/`。可只读查阅原题、相关仓、旧研究、依赖缓存及线上工程。按自然批次只提交本单元，保留他人修改、原有远端与私有仓自动同步，不手动推送或对外发布。
* 本机 Apple M2 八核、24 GB 内存与其他任务共享。优先保障 Ising，其次为 Atlas 形式化。使用 Lean、elan、Lake 等，复用已有 mathlib 缓存和 Lake overrides。避免重复大依赖与并行全量构建。
* 主端和子代理均在实际工作目录给每项编译或重核验命令加前缀 `/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1`。每次只包一项真实命令，已有脚本只包最外层，不嵌套同锁。每端只排一项编译。只读与写稿无需加锁。暂缓未启的大批次和整套重放，仅对必要短编译和直接影响交付的验收使用此单队列，每段一到两个模块。已在运行的任务自然结束。
* 可联网查找文献、上游源码和依赖，可自主安排 GPT-6.3-Astra 子代理，不另开 hc。必要数学输入可定向向 t14d 核准。日常进展记录于本端，常规交付和恢复入口只报 `t147`。原题突破、重大纠错和需决策事项直报 `t13y`，不双发。持续到任务完成、Owner 另有指令或 codex1 周额度低于 1%。共享账号消耗不全归于本任务。

## 证明推进

围绕目标定理补齐关键缺口，复用适用的证明和库。开始新模块前先查本地成果和最新上游，核对 OpenAI、Anthropic、Google DeepMind 及专业工程的实际声明、假设、传递公理、版本与许可，优先直接引用或最小移植。记录复用结果及未能直接复用的原因。日常采用增量构建、复用编译结果。

不得引入额外公理、导入含目标占位的 Challenge、弱化陈述或改写原题来冒充证明。有限样本、带未证假设的推论与替代定义下的定理须明确标出适用范围。

将未完成的 Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中，暂时不能构建的源码也要保留。有复用价值的补充证明和备选路线也可保留。在 `work/STATE.md` 中按自然阶段记录净新增源码、构建范围、时间、剩余条件和材料用途，方便后续接续工作。目标或工作方式发生变化时，同步修订对应说明。

## 交付

正式工程放在 `output/lean/`，交付前实际编译。随附独立恢复所需的证明源码、采用或修改的第三方代码、工具链与依赖版本、许可和恢复说明。参考原文与采用版本保存在 `input/`。

核对最终定理的实际完整 Lean 类型，保留全部参数和假设，包括隐式参数与类型类参数。说明自定义概念和未证条件，实际运行 `#print axioms`，适用时按锁定版本运行 Comparator。保留审计记录、引理到原稿的映射和可供双语稿件使用的说明。Owner 核对陈述是否表达了原题，Lean 检查证明的正确性。
