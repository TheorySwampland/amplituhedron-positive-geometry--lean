# 第四复面在实点处不正规

这是 [ABL 附录 A.2](../input/README.md) 通常正规性约定下的独立障碍。A.1 的 [Global](../output/lean/Boundary/Global.lean) 未导入此路线。这里没有把“通常正规”读作覆盖所有放宽定义的要求。若在正规化上重选分支，或修改内点与边界规则，需要另外论证。

## 路线

[四墙稿 §3.1](../input/four-wall.tex) 通过双有理映射的纤维讨论正规性。以下采用[秩证书附录](Transversal.md)的分式方法。它在与 A.1 相同的负判别式实点工作，直接证明复局部环不整闭。

设 $P$ 是真实四叶片 $T$ 的复消失理想。其素性来自双向有理窗口与延拓。取 $p$ 为中央实点。闭口图的开片保证 $p\in V(P)(\mathbb R)$。设 $A,B$ 为商图中后两叶的两个二阶矩阵。每个顶行 $x$ 的前两项记为 $d,e$，二次式为

$$
Q(d,e)=\det\left(A(d,e)^{\mathsf T},B(d,e)^{\mathsf T}\right)
=\alpha d^2+\beta de+\gamma e^2.
$$

* [Pencil](../output/lean/Boundary/Pencil.lean) 直接把三个秩方程的三阶子式相加减，得到 $dQ=0$，另一组列给出 $eQ=0$。两项同时为零时 $Q=0$ 仍然成立。故 $F=\beta d+2\gamma e$ 与 $D=\beta^2-4\alpha\gamma$ 满足 $F^2=Dd^2$。不需要先把实横截线延拓到退化点。
* [RationalPencil](../output/lean/Boundary/RationalPencil.lean) 在两主元之积 $G$ 非零处给出 $F=a/b,D=c/f$，其中各字母代表实多项式。分母在 $p$ 非零。[RationalSquare](../output/lean/Boundary/RationalSquare.lean) 再乘 $G$ 的分子一次，保证清分母后的关系在整个 $T$ 上成立。这个额外因子在 $p$ 非零，可在整环中消去。所得等式为 $(af)^2=(cf)(db)^2$。因 $D(p)<0$，有 $(cf)(p)=D(p)f(p)^2<0$。
* [NonNormal](../output/lean/Boundary/NonNormal.lean) 使用第一叶的首项为一，在任一生成点至少有一根顶行的 $d$ 非零。取这样一个行号。这个多项式在坐标环中非零，虽然它在 $p$ 本身消失。
* [RealLocalRing](../output/lean/Boundary/RealLocalRing.lean) 实际构造 $R=\mathbb C[y]/P$ 及在 $p$ 的取值映射，证明其核 $\mathfrak m_p$ 极大。因生成片是实点，逐系数复共轭保持 $P$，且与所有实点处的取值相容。[LocalSquare](../output/lean/Boundary/LocalSquare.lean) 将二者延伸到 $R_{\mathfrak m_p}$。
* 若局部环整闭，[NegativeSquare](../output/lean/Boundary/NegativeSquare.lean) 表明分式 $w=af/(db)$ 的首一关系 $w^2=cf$ 保证 $w$ 已在局部环中。共轭固定分子分母，所以也固定 $w$。在 $p$ 处 $w$ 取实值，其平方不能为负。这给出指定局部环的矛盾。

## 结论的量词

[审计](../output/lean/audit/Normal.txt) 先打印复坐标环及其局部化，再核对全部参数和传递公理。`open_non_normal` 在共同正数据邻域对显式第四素理想证明上述局部环结论。这里只用生成点的秩方程与实点归属，不需要该点在第四实区域中取内点。

[NormalRecursion](../output/lean/Boundary/NormalRecursion.lean) 为通常正规情形单独取仿射必要条件 `NormalRequired`。在每个正维父集上只要求有限符号、所有实点的复局部环整闭和同一 A.1 子区域的逐层传播。零维只要求实点处整闭。没有实流形图册、稠密内点或定向要求。基于 [Trace](../output/lean/Boundary/Trace.lean) 和 [Selection](../output/lean/Boundary/Selection.lean)，四个切割依次必须被选取，故 `normal_failure` 排除该版本的实 Zariski 开集。结论没有涉及另外的留数定义，也没有证明奇点必定处在某个余维一分量的一般点。

## 上游

沿用主工程锁定的 [Mathlib 分式整性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L244) 和[局部化](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Localization/Defs.lean#L540-L615)。两个图的标量分式沿用主线从 GDM 适配的规则。另核对 GDM [NormalLocus](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Normalization/NormalLocus.lean) 和 [MonomialCurveNormalization](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Singularity/MonomialCurveNormalization.lean)。前者讨论一般正规轨迹，后者处理单项式曲线。两者均需要另外构造本题的实点、共轭和整分式。本单元直接复用 Mathlib 的相应环论接口，未引入额外概形工程。
