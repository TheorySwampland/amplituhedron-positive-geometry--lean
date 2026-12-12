# 仿射图上的分式与闭包

[图的基本定义](../output/lean/Boundary/Affine.lean)使用实坐标、复系数多项式和复素理想。这里把实坐标上的分式零关系接到复代数闭包。适用位置是[四墙稿](../input/four-wall.tex)第二节的标架恢复和第三节的局部实点识别，以及[复核稿](../input/amplituhedron-update.md#coordinate-reduction)中三阶子式的延伸。

## 接口

* [Rational.lean](../output/lean/Boundary/Rational.lean) 中的 `Boundary.Affine.RatOn S f` 要求有两个实多项式 $p,q$，在整个指定集合 $S$ 上 $q$ 不为零且 $f=p/q$。$S$ 可以不是开集，$f$ 在 $S$ 外的取值不受约束。适用于任意指标类型。分式运算支持限制、替换、取倒数、有限和积、多项式复合和坐标复合。倒数另须分子在 $S$ 上处处非零。
* `RatOn.zero_equation` 把分子沿 $\mathbb R\to\mathbb C$ 映射，得到在 $S$ 上与 $f$ 有相同零点的复多项式。`RatOn.eq_zero_of_mem_realLocus_of_le` 取 $T\subseteq S$，假定 $f$ 在 $T$ 上为零，$T$ 的复消失理想包含于素理想 $P$，证明 $f$ 在 $V(P)(\mathbb R)\cap S$ 上为零。若 $P=I(T)$，用 `RatOn.eq_zero_of_mem_realLocus`。若原始生成集不全在 $S$ 上，须另证所用生成片的稠密性，或先把分子乘以在例外点上消失的多项式。
* [MatrixRational.lean](../output/lean/Boundary/MatrixRational.lean) 用矩阵乘法、向量左右乘、子矩阵、行列式、伴随矩阵及逆矩阵各分量的分式运算表达仿射图。逆矩阵要求行列式在指定集合处处非零。行列式和伴随矩阵无需该假设。
* 这些结论保留了实图的分母条件。它们本身没有选取真实的递归边界分量，也没有证明某片的实可达性、维数或外部正数据的开性。

**English.** The pullback calculations use real affine coordinate functions represented by single fractions on a specified domain. Clearing the denominator and extending the real numerator to a complex polynomial transfers a vanishing equation from a generating set to the real points of its complex Zariski closure wherever the original denominator stays nonzero. Matrix inversion requires a nonzero determinant on this domain. The argument does not by itself identify a component of the algebraic boundary or establish reachability.

## 来源

* 分式运算参考并精简适配 Google DeepMind [RegularMap.lean 第 82–170 行](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/RetractRational/RegularMap.lean#L82-L170)，提交 `6fbdced1be1cb1154052f19f5ca64052e32dc819`，Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，[Apache-2.0](../output/lean/PaperLib/LICENSE)。原文件 SHA-256 为 `b71d5038fe273c292fd607d1e1cf176048f47d048fa0f00a34272971c098866d`。[全局分式表示定理](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/RetractRational/RegularMap.lean#L468-L477)假设有限坐标、线性有序域，函数定义域是子类型。本题已给出单一分式的分子分母，只需分式代数。保留原计算思路，直接使用单一表示，省去相对 Zariski 开覆盖、实零点定理等依赖。
* Mathlib 锁定 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`，Lean 4.37.0-rc1，Apache-2.0。直接引用 [MvPolynomial.eval_map 和 eval₂_comp](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/MvPolynomial/Eval.lean#L430-L443)、[行列式展开](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L65-L70)、[伴随矩阵的换行公式](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Adjugate.lean#L193-L195)和[逆矩阵公式](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L170-L171)。
* 2026-12-12 UTC 以 `git ls-remote` 核对以下仓库及 GDM 主仓的 HEAD 均与引文提交一致。[OpenAI 正则映射坐标](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/ReferenceFamily/Intrinsic/RegularMapCoordinates.lean)，对象是概形上线丛的局部平凡化。同仓的 [RationalMapProducts](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/ContingencyTables/Transport/RationalMapProducts.lean) 处理离散概率分布。未引入这两份 Lean 4.34.1、Apache-2.0 源码。另在 [Anthropic](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b)（Apache-2.0，多工具链）文件树按模块名及 [RealAlgebraicGeometry](https://github.com/matematiflo/RealAlgebraicGeometry/tree/2264c4433e80a3cfcb6625e2073e717f41c287d4)（Lean 4.3.0，Apache-2.0）项目说明查重，未发现优于上述单分式接口的直接替代。

## 核验

在 `output/lean/` 运行以下单项命令。类型及传递公理的检查脚本为 [Audit.lean](../draft/rational/Audit.lean)。

```sh
../../work/check lake build Boundary.MatrixRational
../../work/check lake env lean ../../draft/rational/Audit.lean
```

2026-12-12 03:39 UTC 单独构建通过，Lake 报 `Boundary.Rational` 4.1 秒、`Boundary.MatrixRational` 2.7 秒。两份源码合计 231 行，包含按单一分式接口改写的标量证明，无独立编译的新增上游依赖。编译器提示某些上游文件为模块系统而设，另有两条 `if_pos`、`if_neg` 的弃用提示。时间未含共享锁排队。

类型和传递公理由单元合并审计，以上两模块的构建结果只代表 Lean 编译成功。另有[有限符号拉回草稿](../draft/rational/Sign.lean)，用 $pq=(p/q)q^2$ 处理正负分母，尚未编译，不在正式导入链中。
