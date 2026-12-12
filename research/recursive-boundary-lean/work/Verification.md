# 核验口径

## 工程

* 锁定版本在 [lean-toolchain](../output/lean/lean-toolchain)、[清单](../output/lean/lake-manifest.json) 和 [来源记录](../output/lean/DEPENDENCY.md)。只使用数学库与随工程保存的证明。源码没有导入 Atlas 的挑战文件。私有题面仓库只提供版本、说明及状态。
* [Kernel.lean](../output/lean/audit/Kernel.lean) 用独立进程导入第一组通过的模块。它列出实际声明和所用定义，逐项运行 `#print axioms`。该检查与重新构建全部模块、独立检查器回放及 Comparator 比对的含义不同。
* [Comparator #6](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/problem/0006-tree-amplituhedron-positive-geometry/status.toml) 的 `formalization` 为 `Blocked`，没有可比对的官方声明，未运行原题 Comparator。未改动共享题面仓。为本单元的必要条件自制一个挑战文件也不能改变这项结论。
* [输入](../input/README.md) 的八份快照用 `shasum -a 256 -c SHA256SUMS` 校验通过。文献权限和代码许可分开记录。进入证明的两份移植都以依赖锁定版本重新编译，是否依赖额外公理由实际打印记录决定。

## 资源

2026-12-12 03:50 UTC 以前，依当时的指令经 `analysis.lock` 执行。切换时，唯一仍在运行的旧命令为 `Reflection` 与 `CoreLimit` 的单线程增量构建。该命令已自然结束。此后所有子代理停止独立排队，仅由主端做与交付直接相关的短核验。每次取得单队列执行权只做一项命令，结束时释放。当前前缀如下。

```sh
/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1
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
