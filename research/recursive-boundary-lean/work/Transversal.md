# 实横截与秩降方程

[独立证书](../input/amplituhedron-update.md#missing-real-fiber)与[坐标约化](../input/amplituhedron-update.md#coordinate-reduction)给出本节的两组输入。采用[自足稿](../input/four-wall.tex)的相邻对、中心对与四个叶面记号。此部分只服务 A.1。它不需要 A.2 正规性、Stein 分解或留数的定义。

## 核验范围

* 2026-12-12 03:46 UTC 前，在共享锁内增量构建了 [Discriminant](../output/lean/Boundary/Discriminant.lean)、[RankDrop](../output/lean/Boundary/RankDrop.lean) 和 [Transversal](../output/lean/Boundary/Transversal.lean)，合计 529 行。最后一项模块构建约 11 秒，不含排队。主审计的 [Kernel.lean](../output/lean/audit/Kernel.lean) 包含判别式、三阶子式和图枢轴的类型及传递公理查询。只有主审计的运行记录能够确认查询结果。
* 截至 03:51 UTC，Owner 已通过协调端停止个别核验。[Extension](../output/lean/Boundary/Extension.lean) 和 [LeafRow](../output/lean/Boundary/LeafRow.lean) 合计 545 行，**此时尚未经 Lean 核验**。下文关于这两个模块的说明描述证明设计。个别运行已经停止，后续构建和公理结果以主端的 [STATE](STATE.md) 与合并审计为准。
* [NoCompletion](../draft/transversal/NoCompletion.lean) 是未经 Lean 核验的六维空间旁证草稿，主链不导入它。该草稿保留 $H$ 中实四平面的维数、包含和四个相交条件。[Audit](../draft/transversal/Audit.lean) 列出后续模块的候选查询，未单独执行。末尾 A.2 附录仅为纸面论证。

## 坐标

以下的叶面编号从 1 起，Lean 下标从 0 起。用外部数据的前八行作基，在商去前两轴的六维空间中，前三叶面各由一对相邻坐标轴张成。末两行的六个投影坐标记为 $u,v$。用两个行向量表示 $D$，以 $D_i$ 表示该标架第 $i$ 列。设 $\delta=\det(D_4,D_5)\ne 0$，归一化列为

$$
E_i=\frac1\delta\begin{pmatrix}
\det(D_i,D_5)\\
\det(D_4,D_i)
\end{pmatrix}.
$$

最后两列组成单位矩阵。商映射 $\pi_E$ 取 $w$ 的前四项，各减去 $E_{i,0}w_4 + E_{i,1}w_5$。[Transversal.lean](../output/lean/Boundary/Transversal.lean) 中的 `project_eq_zero_iff` 鉴别这个映射的核。表示第三、四叶面时，以 $x,z$ 表示它们在商空间内的两根生成向量。分成上下两块得到 $2\times2$ 矩阵 $L$ 与 $R$。在 $\det L\ne0$ 处，图矩阵为 $RL^{-1}$，采用左乘列向量的约定。`graph_contains` 验证两根向量确在图上。

样本 $D_0$ 是 [Leaf.lean](../output/lean/Boundary/Leaf.lean) 中的 `Reach.D₀`。$\delta=68$。由 `reference_normalize`、`reference_third`、`reference_fourth` 得到两个图枢轴为 $288/17$ 和 $171/17$，图矩阵为

$$
A=\frac1{72}\begin{pmatrix}37&-13\\ -11&35\end{pmatrix},
\qquad
B=\frac1{171}\begin{pmatrix}67&-24\\ -12&63\end{pmatrix}.
$$

[Discriminant.lean](../output/lean/Boundary/Discriminant.lean) 使用二次型 $Q(a)=\det(Aa,Ba)$ 的判别式 $\Delta$。引理 `disc_pencil` 直接给出与二次特征方程相同的判别式，保留了因子 $(\det B)^2$。`graph_certificate` 给出 $\det A\ne0$、$\det B\ne0$、$\Delta/(\det B)^2=-152/42849$ 和 $\Delta<0$。实开性来自图枢轴非零和连续函数的严格负性。其参数可以同时改变 $D,u,v$。原题中正矩阵开集与这些图坐标的衔接见 [OpenData.lean](../output/lean/Boundary/OpenData.lean)。

## 从支撑到闭包

[LeafRow.lean](../output/lean/Boundary/LeafRow.lean) 将真实源标架投到商图。图坐标 $y$ 的两根上行记为 $y_0,y_1$，下行加上最后两列单位阵后构成 $E$。由主元块乘图等于自由块，对源标架的每一行消去下行，留下其两个中心坐标乘 $y_0,y_1$ 之和。第四行的这两个系数已包括外部数据末两行的中心贡献。四壁同时闭合时，以下四个向量都能如此表示。

$$
(1,x_0,0,0),\quad (0,0,1,x_1),\quad
\pi_E(e_4+x_2 e_5),\quad \pi_E(u+x_3 v).
$$

[Extension.lean](../output/lean/Boundary/Extension.lean) 中 `FourLeafRows` 精确写出这组关系。若两个图枢轴非零，前两根向量使 $P=\langle y_0,y_1\rangle$ 的维数达到 2，后两根向量非零且在各自的图上。因而 $P$ 是两轴和两图的公共横截平面。这里先证明生成集上的关联几何，再用多项式延伸。

令 $x=(a,b)$，$w=(c,d)$，每块各有两个坐标。定义关于 $w$ 的线性方程组

$$
M(x)w=\big(\det(a,c),\ \det(b,d),\ \det(b-Aa,d-Ac),\ \det(b-Ba,d-Bc)\big).
$$

`system_apply` 把矩阵乘法与四个行列式对应。对于 $x\in P$，每个投影在 $P$ 内有非零核，所以像的维数至多为 1。于是 $P\subseteq\ker M(x)$，由维数定理得 $\operatorname{rank} M(x)\le2$。该结论给出两根上行分别对应的全部三阶子式为零。

`transfer_nonzero_chart` 允许部分生成点的图枢轴为零。设 $g$ 是两个图枢轴之积，$f$ 是一个三阶子式。取全空间上刻画 $g=0$ 的复多项式 $a$，以及 $g\ne0$ 上刻画 $f=0$ 的复多项式 $b$。$ab$ 在全体生成点为零。因而在它们的复 Zariski 闭包中处处为零。在闭包的实点中只要 $g\ne0$，必有 $f=0$。这一步只延伸多项式恒等式。实横截平面在闭包上可能不存在。

## 负判别式的后果

[RankDrop.lean](../output/lean/Boundary/RankDrop.lean) 的 `eq_zero_of_minors` 不要求正数据，结论是只要 $\Delta<0$ 且 $M(x)$ 的三阶子式全部为零，就有 $x=0$。证明直接取若干三阶子式，包含 $a=0$ 和 $b=0$ 的情形。

* 若 $a\ne0$，前两行和任一图行的两个三阶子式强制 $\det(Aa,b)=\det(Ba,b)=0$。负判别式意味着 $Q(a)\ne0$，所以 $b=0$。第一行和两图行的三阶子式遂给 $a_iQ(a)=0$，矛盾。
* 若 $a=0$，取第二行和两图行。设 $b=(r,s)$，相关三阶子式为 $r$ 或 $-s$ 乘 $\det(A^{\mathsf T}(s,-r),B^{\mathsf T}(s,-r))$。转置不改变判别式，故 $b=0$。

由此 `no_common` 排除了实公共横截平面。更重要的是，`eventually_central_of_fourLeafRows` 将两根上行的秩方程用于整个实点集。它以生成集的消失理想、四叶关系和参考点的负判别式图条件为前提，推出实点集在参考点附近只有两根上行均为零的点。这样也排除了投影秩三的点。证明相邻第三层的真实可达边界覆盖该处、参考点确在所选第四层，以及第四层作为除子所需的维数与不可约性，分别是其他步骤。

## 独立结论

`Pivot.sparseGraph_central_near` 还允许稀疏源的十二个参数取任意实数，只要求图主元非零。它直接约束这一更大集合的复 Zariski 闭包的实点，未使用选定的不可约分量。在给定正外部数据和满足 `Valid` 的参考点附近，所有这些实点都只有零上行。该结论单独提供的是上包含。下包含用另一组严格四壁参数的退化与多项式延拓。

## 上游

* 直接引用锁定的 Mathlib [31ce06ea](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8)（Apache-2.0）。用到 [quadratic_ne_zero_of_discrim_ne_sq](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/QuadraticDiscriminant.lean)、[det_fin_two 和 det_fin_three](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L834-L854)、[rank_submatrix_le 和 rank_of_det_ne_zero](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Rank.lean)、[finrank_range_add_finrank_ker](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L173-L176) 和 [continuousAt_matrix_inv](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Instances/Matrix.lean)。
* 分式接口由本单元 [Rational.lean](../output/lean/Boundary/Rational.lean) 和 [MatrixRational.lean](../output/lean/Boundary/MatrixRational.lean) 给出。前者适配 Google DeepMind [PaperLib 的 RegularMap](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/RetractRational/RegularMap.lean)（Apache-2.0）。本节直接调用其单一分母与消失方程接口。
* 上游 [PluckerQuadric/Basic](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/ExteriorAlgebra/PluckerQuadric/Basic.lean) 在四维标架上证明 Plücker 二次型的零向量对应可分解的二向量，可供自足稿的 Klein 二次曲面路线使用。本节直接在两份二维坐标上证明三阶子式的必要条件，因而没有引入该外代数库与其 TauCeti 依赖。[AffineZariski](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Variety/AffineZariski.lean) 以同一域内的闭包为对象。本节需要在实生成片上取复消失理想，故直接复用 Mathlib 的消失理想、零点集和本单元的 `RatOn.zero_equation`。
* 检索了 OpenAI [math 231fff3d](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI)、Google DeepMind [PaperLib 6fbdced1](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib) 与论文分仓的本机公开源码索引，另查 [Anthropic 的 formal-math 目录](https://github.com/anthropics/formal-math)。没有找到这组具体四线图、负判别式与秩降的成套定理。[RealTransversal.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2303.16467/Papers/arxiv_2303_16467/RealTransversal.lean) 处理实凸集的仿射直线和超平面横截，假设与本节的四条射影直线不同。未移植该文件。

## English correspondence

In the quotient by the central pair, use the last two entries of the two-row frame as pivots. In the resulting four-dimensional quotient the first two leaves become coordinate planes and the other two become graphs. Their graph matrices act on columns. The polynomial discriminant is that of the binary form $a\mapsto\det(Aa,Ba)$. The example gives the normalized value $-152/42849$.

For a point in the generating patch, let $P$ be the span of the two upper free rows of the graph chart. The first two leaf relations show that $P$ has dimension two. The other two give nonzero intersections with the graphs whenever the auxiliary pivots are valid. For each $x\in P$, the four alternating equations in a test vector $w$ vanish on $P$, so every three-row, three-column minor of their coefficient matrix vanishes. Multiply the numerator of each minor by a polynomial detecting the exceptional pivot locus. This yields polynomial equations valid on the entire generating set and hence on its complex Zariski closure.

On the real locus with negative discriminant the rank equations force both upper rows to vanish, even at points at which only a one-dimensional projected span could have survived. This proves the upper inclusion in the local description of the real locus. Membership of the central planes in the chosen fourth component and their occurrence on the preceding Euclidean boundary require separate arguments. The obstruction uses Appendix A.1 independently of the normality convention in A.2.

## 附录　同一点的 A.2 代数论证

**后续进展**　[局部环证明](Normal.md)和[传递公理审计](../output/lean/audit/Normal.txt)已在 05:13 UTC 完成。Lean 从三阶子式的线性组合直接推出二次关系，以下保留最初的几何推导。 它补充[自足稿中的两点纤维证明](../input/four-wall.tex)，也可以使用与 A.1 相同的负判别式实点。这里需要真实的复不可约分量，不能把四个方程的全部公共零点当作同一个分量。

设 $T$ 为非空实生成片，每一点都满足 `FourLeafRows`。假设 $I=I_{\mathbb C}(T)$ 是素理想，$F=V_{\mathbb C}(I)$。设 $p\in F(\mathbb R)$，在 $p$ 处两图枢轴均非零且 $\Delta(p)<0$。记 $R=(\mathbb C[y]/I)_{\mathfrak m_p}$，$K=\operatorname{Frac}(R)$。下面说明 $R$ 不整闭。

1. **选线。** 对两个图枢轴均非零的每个 $t\in T$，上两行张成的平面 $P_t$ 含有前两根给定的叶向量，故
    $$
    P_t=\langle (a,0),(0,b)\rangle,\qquad a=(1,x_0)^{\mathsf T},\qquad b=(1,x_1)^{\mathsf T}.
    $$
    非零的第三叶向量在 $P_t$ 与图 $A$ 中，写成 $(s a,r b)$，则 $s\ne0$。理由是图向量的第一块为零时，整个向量都为零。因此 $Aa=(r/s)b$。第四叶向量同理给出 $Ba\in\langle b\rangle$。两根上行各自的第一块均在 $\langle a\rangle$ 中。记第 $i$ 根上行的第一块为 $(d_i,e_i)^{\mathsf T}$，其中 $d_i=y_{i0}$、$e_i=y_{i1}$。即使该块为零，也有
    $$
    \det\!\left(A\binom{d_i}{e_i}, B\binom{d_i}{e_i}\right)
    =\alpha d_i^2+\beta d_i e_i+\gamma e_i^2=0.
    $$
    这里 $\alpha,\beta,\gamma$ 依次为 `disc` 中送入 `discrim` 的三个参数。

2. **函数域恒等式。** 两个图矩阵分别只有一个枢轴分母，记两枢轴之积为 $g$。上式乘 $g$ 清除分母后是多项式，可能只在 $T\cap\{g\ne0\}$ 上为零。再乘一次 $g$ 就在整个 $T$ 上为零，因而属于 $I$。由于 $g(p)\ne0$，在 $R$ 中 $g$ 是单位，三个系数都属于 $R$，二次关系也在 $R$ 中成立。由第一叶的支撑关系，$d_0,d_1$ 在 $T$ 的任何一点都不同时为零。选取一个不恒为零的 $d_i$，则 $d_i$ 在 $K$ 中可逆。这个选择无需 $d_i(p)\ne0$，事实上中心点上两者均为零。

3. **整性与实值。** 在 $K$ 内令 $\lambda=\beta+2\gamma e_i/d_i$，则
    $$
    \lambda^2-\Delta=\frac{4\gamma}{d_i^2}(\alpha d_i^2+\beta d_i e_i+\gamma e_i^2)=0,
    \qquad \Delta=\beta^2-4\alpha\gamma\in R.
    $$
    这是首一整性方程。复共轭逐系数作用并固定变量。$T$ 全由实点组成，故 $I$ 在该作用下稳定。实点 $p$ 的极大理想也稳定，所以共轭作用延伸至 $R$ 和 $K$，并与 $R\to\mathbb C$ 的取值映射相容。所有外部参数和分式系数均为实数，因此 $\lambda$ 作为 $K$ 的元素受共轭固定。若 $R$ 整闭，则 $\lambda\in R$。由于 $R\hookrightarrow K$ 是单射，共轭在 $R$ 中也固定 $\lambda$，因而 $\lambda(p)\in\mathbb R$。这与 $\lambda(p)^2=\Delta(p)<0$ 矛盾。

因此在上述生成片、素理想与实点归属得到核实后，A.2 的通常正规性假设会在这一实点处失败。此论证不要求该点本身属于指定正区。后者对 A.1 的实内点矛盾仍然必需。这里没有推出奇性位于某个真实边界除子的一般点，也没有处理改用正规化空间的定义。
