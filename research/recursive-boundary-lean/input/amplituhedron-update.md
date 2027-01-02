# Amplituhedron #6 · Boundary Review

2026-12-12。独立复核 [10884f66 的原稿](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/ATTEMPT.md)。**在 Atlas 指定的 ABL §2.1 和附录 A 下，否证成立的证据充分。** 对 $(k,n)=(4,10)$，共用标签对 $(1,2)$ 的四道边界给出实际第四层分量 $F$。它的复维数是 $12$，复簇非正规。更直接的障碍来自实点。按 A.1 的相对拓扑取内点，$F$ 的指定实区域同时有局部维数为 $12$ 和 $8$ 的内点，不能是要求的十二维流形。第二项不依赖 A.2 中对正规性的措辞。建议优先审定和形式化实内点证法，将复非正规性保留为独立定理。

这是对[此前查重结论](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/screen/field.md#amplituhedron-6)的增量复核。这里只判断定稿前的数学论证和工程可行性，尚未做 Lean 核验，也没有外部同行评议的记录。[Comparator](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/problem/0006-tree-amplituhedron-positive-geometry/statement.md) 的完整正几何题面仍为 `Blocked`。不据此更新研究登记。

## Definition

[Atlas 原题](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/06-tree-amplituhedron-positive-geometry.md#L7-L17)和[奇异边界说明](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/06-tree-amplituhedron-positive-geometry.md#L31-L37)对**每个** $k\ge1,\ n\ge k+4$ 要求存在非空实 Zariski 开集，覆盖其中**所有**有序最大子式正的 $Z$。只要有一个固定的 $(k,n)$，且结论在正矩阵的某个非空欧氏开集上处处失败，就能否定原题。任一非空实 Zariski 开集都与它相交。单个有理样本尚不够。原稿证明的范围更强，包含每个正的 $10\times8$ 矩阵。

* [ABL v2 §2.1](https://arxiv.org/pdf/1703.04541v2#page=8) 将附录假设写入定义。[原文](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L406-L417) 的 P1 逐层要求每个边界对仍是正几何，P2 要求唯一非零有理顶次形式、指定留数且无其余奇点。顶层的极点表不能代替 P1。
* [A.1](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L4496-L4509) 先在 $X(\mathbb R)$ 中取内点 $S^\circ$，要求它是维数 $\dim_{\mathbb C}X$ 的定向实流形且 $\overline{S^\circ}=S$。再对 $S\setminus S^\circ$ 的复 Zariski 闭包取余维一不可约分量 $C$，子区域为 $\overline{\operatorname{int}_{C(\mathbb R)}(C(\mathbb R)\cap (S\setminus S^\circ))}$。此处取的是 $C(\mathbb R)$ 的相对内点，未先删奇点或低维实开片。
* [A.2–A.3](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L4527-L4547) 把正规性列为全篇默认前提，同时使用了通常如此的限定语，并允许另行放宽。其用途是保证每条除子与母簇光滑部分的交开且稠密，从而能在一般点取普通对数留数。[§5.3](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L752-L758) 明确对边界曲线使用正规性，又标出[§5.3.1 的退化例子](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/input/arxiv-1703.04541v2/source/positive.tex#L878-L901)放宽了这一要求。按默认读法，第四层非正规已足够。若放宽，仍有 A.1 的独立矛盾。

## Actual Boundary

### Local Chart

核对 [proof.md §1](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/proof.md#L9-L45)。在 $E=\mathbb C^8$ 中写 $z_i=Z_i$，$U=\langle z_1,z_2\rangle$，$p:E\to H=E/U$，$P_i=(2i+1,2i+2)$，$L_i=\langle pz_{2i+1},pz_{2i+2}\rangle$。任三块直和为 $H$。记 $[Y;I]$ 为 $Y$ 的四行标架与指定四行 $Z_I$ 拼成的行列式。取

$$
q_i=\frac{[Y;12P_i]}{[Y;3456]},\qquad
C_i\big|_{12}=(-1)^{i-1}(a_i,b_i),\qquad C_i\big|_{P_i}=(1,x_i),
$$

其余为零，$a_i,x_i>0$，$b_i/a_i$ 严格递减且为正。

1. **两侧均须检查。** Cauchy–Binet 展开中，固定的相邻两对越过其它指标的总次数为偶数。对任意非负原像，分子、分母在非负标架中同号或为零。在分母图上 $q_i\ge0$。给定的 $C$ 中，取同一块两列的子式为零，其余子式严格正。取两中心列且缺 $i<j$ 时符号为 $b_i a_j-a_i b_j>0$。分母有 $1279$ 项严格正，四个分子因支撑为零。
2. **原有十二个方向。** 置 $v_i=z_{2i+1}+x_i z_{2i+2}$，$B=pY$。任意两整块配另两块各一根所选向量给出 $H$ 的基，见添加 $12$ 后的正子式展开。因此 $B\cap L_i=\langle pv_i\rangle$。从交线恢复四个比值，再从 $pv_i$ 在 $Y$ 中的唯一提升恢复八个中心坐标。取非零主元作消元即可给出光滑左逆，故秩为 $12$。
3. **四个法向。** 按顺序做 $4\to5,5\to4,8\to9,9\to8$ 的相邻加列，系数为 $t_i$。当 $t_i=0$ 时，即使其余操作都保留，第 $i$ 行仍局限于 $12P_i$。于是 $q_i=t_i h_i$。在原点取接收块的两列和另外两个未动块各一列，四次的子式线性系数依次为 $x_1x_2,1,x_3x_4,1$。其余项非负，故 $h_i(0)>0$。连同前一步得到秩 $16$。逆函数定理给出全维局部图，非负象限全部可达，任何负坐标均违反前述必要条件。其它原像不能补入另一侧。

### Recursive Component

[proof.md §2](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/proof.md#L47-L70) 依次置 $t_1,\ldots,t_j$ 为零，剩余坐标取正，得到父区域边界的开片。独立微分保证每个前缀交在此处光滑，故只有一个经过开片的不可约分量，实光滑开片在它里面 Zariski 稠密。父边界的闭包是真代数子集，因为在有限仿射图中，半代数区域的有限个非恒零符号条件离开零集后局部不变。因此该余维一分量在整个代数边界中极大。A.1 的相对内点再闭包保留局部闭面，且不越出闭父区域。严格参数集连通，各前缀交沿它光滑，所选分量保持一致。

**不可将四个等式的整个交当作第四层。** $Y\cap U\ne0$ 已使四式同时成立，单这一族一般就有 $1+\dim\operatorname{Gr}(3,7)=13$ 维。必须识别承载实开片的 $12$ 维分量。

## Complex Obstruction

置 $M=\{B\in\operatorname{Gr}(4,H):B\cap L_i\ne0\ \forall i\}$，取约化结构。四块各选一条线，独立时张成唯一 $B$。正参数处可从 $B$ 恢复四条线，因此像闭包不可约且维数为 $4$。相依情形必须核查，因为下面两点恰在这一部分。

* 加法映射 $\bigoplus_i L_i\to H$ 的核为二维，向任一块的投影都是同构。相依的四条线由核的一条线决定，张成三维，延拓为四维再需 $\mathbb P^2$。这部分维数至多 $3$，而四个 Schubert 超曲面在八维空间中的交每个分量至少四维。故 $M$ 不可约。[正文](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/proof.md#L59-L61) 还给出了显式退化。
* $\Gamma=\{(B,Y):B\in M,\ Y\subset p^{-1}B\}$ 是纤维 $\operatorname{Gr}(4,6)$ 的相对 Grassmann 簇，不可约、射影、维数 $4+8=12$。在 $Y\cap U=0$ 的非空开集上，$B=pY$ 给逆。投影像闭，包含上述实开片，故恰为 $F$。这同时证明映射到 $F$ 是适当双有理的。

[proof.md §3](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/proof.md#L72-L92) 把 $H$ 识别为 $A^3$，$A=\mathbb C^2$，前三块为坐标副本，第四块为对角。令 $N=\operatorname{diag}(3,4)$，$g(a,b,c)=(b-2a,c-Na)$，$D=\ker g$，$Y_0=p^{-1}D$。四块在 $H/D$ 中成为两个坐标块和 $N/2,N-I$ 的图像。与它们都相交的二平面必为 $\ell\oplus m$，且 $m=(N/2)\ell=(N-I)\ell$。矩阵 $(N-I)^{-1}N/2$ 有两个不同特征值 $3/4,2/3$，仅两条不变线。

**独立排除额外分量。** 对每一选择 $\xi=e_i,\eta=e_j,\ i\ne j$，令 $N\eta=\lambda_j\eta$。对应的 $B_i$ 由三个坐标副本的 $\xi$ 和 $(\eta,2\eta,\lambda_j\eta)$ 张成。分别在三份坐标中换成 $\xi+s\eta,\xi+2s\eta,\xi+s\lambda_j\eta$，保留对角向量 $(\xi,\xi,\xi)$。前三个向量的和减去对角向量后除以 $s$，恰为上述第四个方向。因此 $s\ne0$ 时四线独立，极限确实给 $B_i$，两点均在同一个主分量中。

复数域有限型纤维只有两个闭点，因而零维，底空间离散，不要求预先证明约化。由 [Stacks 02UP](https://stacks.math.columbia.edu/tag/02UP) 可缩小到 $Y_0$ 的开邻域令投影有限。若目标正规，则 [Stacks 0AB1](https://stacks.math.columbia.edu/tag/0AB1) 迫使这个有限双有理映射同构，矛盾。也可直接使用[斯坦分解的连通纤维判据](https://stacks.math.columbia.edu/tag/0AY8)。这里不需要源簇正规，也不需要 $Y_0$ 落在正区。这个论证本身尚未说明非正规性出现在余维一。

## Real Obstruction

[real-interior.md](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/real-interior.md) 的关键是同时证明两件事。其一，存在 $Y_D=p^{-1}D$ 的实开片在 $F(\mathbb R)$ 内局部只有八维。其二，第三层的真实边界覆盖这片开集。

1. [缺少实补全](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/real-interior.md#L16-L27)。任意复二平面 $D\subset H$ 都可扩张为 $B\in M$。在 $\mathbb P(\bigwedge^2(H/D))=\mathbb P^5$ 中至多四个线性条件留下至少一条射影直线，必交复 Klein 二次曲面。若实 $D$ 没有实补全，$Y_D$ 的邻域可避开紧集 $\pi\Gamma(\mathbb R)$。实 $Y\in F$ 如满足 $\dim pY=4$，补全就是 $pY$。如秩为 $3$，补全由 $H/pY$ 中一条线决定，须落在若干实线性子空间之交，复解必给实解。因此该邻域内实 $Y$ 只能有 $\dim pY=2$，即 $U\subset Y$。这族实维数为 $\dim\operatorname{Gr}(2,6)=8$。
2. [进入第三层边界](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/real-interior.md#L29-L63)。保留第四个开口，令 $v_4(t)=v_4+t\lambda_4 z_8$，其中 $\lambda_4$ 是 $z_9$ 系数。前三个叶方向和 $\langle pz_8,pz_9,pz_{10}\rangle$ 中的交线恢复四个方向与 $t$。这里仅用叶向量的秩条件，范围对严格正的六坐标核心一致。前三个开口的法向仍为正，沿 $t>0$ 得到同一第三层。令核心趋于两个中心轴与 $K\in\operatorname{Gr}_{>0}(2,4)$ 的直和，得到闭第三层中的 $Y_{D_t}$。固定叶参数与 $t$ 后，严格核心稠密使整个复核心 Grassmann 簇落在第三层。取 $D_t$ 的基 $d_1,d_2$ 和在 $B_t$ 内的补基 $b_1,b_2$，使用它们的提升造两条弧 $\langle z_1+\epsilon b_1,z_2\pm\epsilon b_2,d_1,d_2\rangle$。因 $B_t\cap L_4=0$，$q_4$ 分子有相反的非零符号，分母保持同号。至少一侧被排除。这一步确保取到的是欧氏边界点。
3. [所有正数据的符号](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/real-interior.md#L65-L137)。按原稿的核坐标，$y_i$ 严格递增，$c=(2,1,1,1)$。令 $a_i=1/(c_i\prod_{j\ne i}(y_i-y_j))$。三次 Lagrange 首项给 $\sum_i a_i c_i P(y_i)=0$ 对 $\deg P\le2$ 成立，$a_3<0$ 且 $\sum_i a_i>0$。第三块的行列式一阶项 $\gamma<0$。若小正 $t$ 有实补全，在 $t=0$ 的唯一性和紧性迫使共同提升修正 $M_0\to0$。相依选线由同一个二次插值矛盾排除。加权和给 $\det M_0\le-bt$，三个未变方程使对称部分 $S=O(t)$，而实矩阵满足 $\det M_0=\det S+\xi^2\ge-Ct^2$，矛盾。
4. [内点维数](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/real-interior.md#L139-L147)。在 $t=0$，四个秩一矩阵的切空间共十二维，共同平移只损失一个反对称方向。加权微分在这些切空间和共同平移上消失，对开口方向取非零值 $a_3\gamma$，故标架秩恢复为 $12$，商掉换基后秩为 $8$。小正 $t$ 仍满秩。由此得到第三层边界中的八维开像。结合第一步，它在 $F(\mathbb R)$ 本身相对开，所以 A.1 取相对内点再闭包会保留它。维数不变性排除十二维流形结构。无论如何选择定向，该矛盾都存在。

**自足稿的替代计算。** 另核对同一尝试的 `output/four-wall.tex` 中 §5 的 Gram 判据，所读快照 SHA-256 为 `ca3059c7d11b10c47d3f8e24c754092a98c9a178406f161043ee277396b29dc1`。在 $N^4/\operatorname{diag}N$ 的块坐标下令 $P_{ij}=\det(A_i-A_j)$，其中 $A_i$ 为二平面标架的四个二阶块。四根投影 Plücker 向量的 Gram 矩阵与 $P$ 互换对边元素，两个行列式相等。$t=0$ 时 $P_{ij}=-c_ic_j(y_i-y_j)^2$，核由上面的 $a$ 张成，三阶主子式为负，故 $\operatorname{adj}P=\rho aa^{\mathsf T}$ 且 $\rho<0$。直接求导给 $a^{\mathsf T}P'a=2a_3(\sum_i a_i)\gamma>0$，所以开口后 Gram 行列式为负。外积型的惯性为 $(3,3)$，这四维子空间的正交补必定号，不含外积平方为零的非零实向量。这也排除了全部实补全，不需要追踪退化选线。两份稿件的符号结果一致。

## Independent Certificate

以下是本次用整数和有理数独立重算的两组局部数据，使用同一个 $Z$，可分别作为 Lean 目标。未运行 Lean。取前八行为 $I_8$，末两行为

$$
z_9=(-9,8,-7,6,-5,4,-3,2),\qquad
z_{10}=(-8,7,-6,5,-4,3,-2,1).
$$

逐一检查了全部 $45$ 个八阶子式。删除 $i<j$ 两行的有序子式恰为 $j-i$。

### Four Walls

取 $a_i=x_i=1,\ b_i=5-i$。$C$ 的 $210$ 个四阶子式中，值 $0,1,2,3,4$ 的个数分别为 $106,68,16,12,8$。全部 $35$ 个不相交循环相邻对支撑中，恰好四个指定分子为零。分母等于 $8$，四个分子对开口参数的导数矩阵是 $8I_4$。

把 $Y=CZ$ 写成左右两块 $[A\ B]$，$\det A=24$。按先四个 $a_i$、再四个 $b_i$、四个 $x_i$、最后四个 $t_i$ 的次序，将每个方向的 $dB-dA\,A^{-1}B$ 逐行展平为一行。所得 $16\times16$ 矩阵行列式为 $1/81$。左乘 $A^{-1}$ 只作可逆变换，故 $A^{-1}B$ 图中的微分确满秩。

### Missing Real Fiber

把 $p z_{j+2}$ 在 $H$ 中记作 $r_j$，以 $r_1,\ldots,r_6$ 为基。取 $v_i=r_{2i-1}+x_i r_{2i}$，再把 $v_4$ 改为 $v_4+t r_6$。令 $V$ 的各行为这些 $v_i$，并取

$$
W=\begin{pmatrix}4&2&2&2\\6&7&11&15\end{pmatrix},\qquad
D=\operatorname{rowspan}(WV),\qquad x_i=1,\quad t=1/2 .
$$

$[r_1;r_2;r_3;r_4;WV]$ 的行列式为 $68$。在 $H/D$ 中用 $L_1,L_2$ 的像作两份坐标，$L_3,L_4$ 的像是以下线性映射的图，按列向量约定书写。

$$
R_3=\frac1{72}\begin{pmatrix}37&-13\\-11&35\end{pmatrix},\qquad
R_4=\frac1{171}\begin{pmatrix}67&-24\\-12&63\end{pmatrix},\qquad
R_4^{-1}R_3=\frac1{1656}\begin{pmatrix}2067&21\\-293&2189\end{pmatrix}.
$$

后者的特征多项式判别式为 $-152/42849$，故无实不变线。再用 $G_{ij}=\det[WV;r_{2i-1};r_{2i};r_{2j-1};r_{2j}]$ 独立检验，保留 $t$ 为变量时 $\det G=2^{23}t(29t-24)$。每项对 $t$ 至多一次，五点有理插值即可核对恒等式。

$WV$ 每次变分按行展平，顺序为四个 $x_i$，接着 $W$ 的第三列两项、第四列两项，最后 $E_{ji}WV$，其中 $i=1,2$ 在外，$j=1,2$ 在内。所得十二阶行列式为 $-2359296$。末四行是换基方向，因此固定 $t$ 已给出八维开像。到此 $t$ 为止，取前 3 块中的任意两整块，接另两块的所选向量，三项六阶行列式按块对 $12,13,23$ 依次为 $8+t,16,24$。另有 $\det[v_1;v_2;v_3;r_6;r_7;r_8]=8$。这验证沿 $0\le t\le1/2$ 的恢复秩条件。

以上严格符号和非零子式对 $Z$ 的小扰动保持，整段的秩条件由区间紧性一致保持。因此配合前面关于实际递归边界的证明，这组数据已经足以排除题面的 Zariski 一般量词。单纯计算这组数值尚未包含该拓扑与代数论证。

## Further Descent

[divisor.md](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/divisor.md#L27-L98) 给出独立加强。沿 A.1 的集合运算继续取边界，即使前面已经不满足正几何，也可考察这些递归实区域。用六列交替符号正交补 $[c,d,p_1,\ldots,p_4]$，依次取 $c=\mu d$、$c=0$、$d=t p_1$，得到九维母面。三步的关键是秩三点的恢复式 $B=(pY+L_2)\cap(pY+L_3)$。两个五维空间在所用图中相加为六维，且都包含任何可能补全，因而交确给唯一 $B$。在 $t>0$ 的实侧趋于 $t=0$，负侧由恢复出的负子式排除。横截线问题在一般 $D$ 有两个简单解，避开坏参数的两解都能由该图取 $t\to0$ 达到。其法向把 $z_2$ 送到 $H/D$ 中两个不同的方向，连同原有八维切空间使母面切维数至少 $10$。奇异集闭，故整条实际除子 $F_8\subset\operatorname{Sing}(F_9)$。这也排除仅要求每条原除子上有稠密母簇光滑开集的读法。

**改定义的界限。** [corank-fold.md](https://github.com/TheorySwampland/research-atlas-cache/blob/49c53dc694e7ecd58870e9128f1f74e55d1f10d7/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/corank-fold.md#L153-L185) 与 [residue-obstruction.md](https://github.com/TheorySwampland/research-atlas-cache/blob/49c53dc694e7ecd58870e9128f1f74e55d1f10d7/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/residue-obstruction.md#L29-L37) 是条件加强稿。其全局提升使用前面各层均有全维流形内点且实区域为这些内点闭包的反设。实内点证法已推翻该反设，不能无条件断言原始实区域等于稀疏参数像闭包。[九形式的强制性](https://github.com/TheorySwampland/research-atlas-cache/blob/49c53dc694e7ecd58870e9128f1f74e55d1f10d7/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/work/residue-obstruction.md#L69-L112) 在此前提下另用 $K_P+P^\partial\sim0$ 及去掉特殊除子后只有常数正则函数。若改为在正规化分支取留数，再要求下降为原除子上的一个有理形式，则二重简单分歧处底面阶数 $b$ 拉回为 $2b+1$，无法给出零阶。若另取迹，正则留数系数 $h$ 给 $(h(\sqrt s)-h(-\sqrt s))/(2\sqrt s)$，仍无极点。这两条判断分别需要分歧处非零正则、正则且分歧值确是下一层边界等输入。原题结论不依赖这些额外约定。把递归对象替换为吹起后的除子或仅在光滑实支中取内点，会改变题面，未在本次获得否证。

## Literature

截至 2026-12-12，复核[前次检索](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/screen/field.md#amplituhedron-6)和[原稿文献表](https://github.com/TheorySwampland/research-atlas-cache/blob/10884f6680dd8b24bdd4993e897f6d06aed409b8/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261211-boundary-projection/source.md)，补查非正规像、四线横截、投影 positroid 簇、实折叠和奇异除子留数。**未找到相同反例的在先公开证明。** 这一结论限于查到的公开版本，并非优先权认定。

* 四条一般直线的两条横截线是经典 Schubert 问题，散射振幅文献已有应用，参见 [Yang，2022](https://link.springer.com/article/10.1007/JHEP08%282022%29168) 和 [Lam，ICM](https://epubs.siam.org/doi/full/10.1137/25M1804959)。[Galashin–Lam，Example 13.12](https://arxiv.org/pdf/1805.00600v1#page=49) 已明确四质量盒在 $(k,m,n)=(2,4,8)$ 时的 positroid 投影次数为二，这正是四对成比例列对应的局部子问题。本稿可单独辨认的增量是把它定位在实际的第四层不可约分量上，并证明无实横截线的一侧仍被 A.1 选入。
* [Lam §7](https://arxiv.org/pdf/2509.25372v1#page=9) 在正规簇上讨论定义和猜想。[An Invitation to Positive Geometries，Remark 3](https://www.samuelfhopkins.com/OPAC/files/proceedings/lam.pdf#page=7) 则单列递归正规性并考虑吹起。这是需要分开报告的两种处理。
* [Koefler–Pavlov–Sinn 的正亏格结果](https://arxiv.org/pdf/2601.11142v2#page=4) 不排除原始公理。[其后续定理](https://arxiv.org/abs/2610.27903v2) 处理 $m=2$。[Galashin 的剖分](https://arxiv.org/abs/2606.03439v2) 与 [Lam 的闭球定理](https://arxiv.org/abs/2612.04015v1) 都允许递归的实代数边界出现上述现象。[Hexagon](https://hexagonmath.org/search?q=amplituhedron) 的 [Hernandez Juan](https://hexagonmath.org/2611.01219v1) 与 [Lam](https://hexagonmath.org/2611.01514v2) 讨论拓扑。原有[本机低秩结论](https://github.com/TheorySwampland/amplituhedron-positive-geometry/blob/e42e629c80f9bad01cb6d25c4b323bc903f83f14/research/tree-amplituhedron-positive-geometry/output/status.md)和[余秩一边界](https://github.com/TheorySwampland/research-atlas-cache/blob/bb1cfd3c0359823e6b8bfcc7095c0398d24cfc7e/problem/0006-tree-amplituhedron-positive-geometry/attempt/20261202-five-span-residue/work/corank-one-split-facet-closure.md)也没有涵盖本例。

## Lean Assessment

先开**独立几何定理**较合适。目标包括四道实际边界的局部图、投影四线在实域无解与复域两解的判据、八维开片的具体有理见证。端内应区分三个完成条件，分别是精确算术、带量词的局部几何、实际 A.1 递归。只有第三项能与内点公理合起来否定原题。未完整定义 P2 时，Lean 的主结论可精确陈述为对应实区域不满足四层 A.1 与 P1 所需的条件，不把占位的正几何谓词算作 Comparator 解封。

### Interface

按 [Comparator 版本](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/lean-toolchain) 和 [Mathlib 锁定](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/lakefile.toml) 核对源声明。外部依赖沿用[此前版本说明](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/partial-field.md#dependency)，Google DeepMind（GDM）PaperLib 为 `6fbdced1`，OpenAI 为 `231fff3d`，分别使用 Lean 4.36.0、4.34.1，与 Comparator 4.37.0-rc1 不同。

* **线性代数与实图。** Mathlib 有 [Matrix.det_fin_two](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L834-L843)、[Submodule.finrank_sup_add_finrank_inf_eq](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L53-L60) 和 [ContDiffAt.toOpenPartialHomeomorph](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L31-L55)。GDM 的 [Matrix.det_mul_eq_sum_powersetCard_fin](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Determinant/CauchyBinet.lean#L662-L674) 基于 [TauCeti 的 Plücker 恒等式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/ExteriorPower/Plucker.lean#L240)。仍要做有序支撑符号、矩阵图、列变换与局部逆。整数证书宜核验显式逆矩阵或消元因子，避免把大阶行列式展开为排列和。
* **实内点和维数。** GDM 的 [IsRealClosed.isSemialgebraic_image_eval](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/RealClosure/SemialgebraicProjection.lean#L477-L502) 可处理有限坐标多项式像。反证时父区域半代数已由 ABL 给出，可直接对有限个符号条件做局部恒定性。[ChartedSpace.not_injective_of_continuous_subtype_of_lt](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/BorsukUlam/InvarianceDomain.lean#L657-L668) 可直接排除十二维流形开片连续单射到八维流形。静态追踪该文件的十个 PaperLib 模块未见 `megatheorem`、`sorry`、自设 `axiom`，尚有 TauCeti 传递依赖。OpenAI 的 [open_eqdim](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/GeometricTopology/InvarianceOfDomain/Embeddings.lean#L95-L108) 提供等维欧氏版本，补零嵌入也可导出所需反证。未验证整体移植或最终公理。
* **复闭包与正规性。** Mathlib 有 [vanishingIdeal_zeroLocus_eq_radical](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Nullstellensatz.lean#L171-L184)、[多项式环 Krull 维数](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L121-L137)、[IsIntegrallyClosed.algebraMap_eq_of_integral](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L244-L249)。走概形路线还可用 [exists_isFinite_morphismRestrict_of_finite_preimage_singleton](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/AlgebraicGeometry/ZariskisMainTheorem.lean#L406-L422) 及 OpenAI [finiteBirational_isIso_of_normal_cover](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Finite/BirationalCharts.lean#L15-L56)。后者要求整概形、有限映射、泛点及函数域同构、整闭仿射覆盖。前者要概形底空间的有限纤维，须把复闭点计数转成这个假设。
* **空间的识别。** [Mathlib 的商 Grassmann 函子](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Grassmannian.lean#L185)、GDM 的 [smoothOfRelativeDimension_toSpec_of_basis](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Grassmannian/AffineChart.lean#L492-L500)、[isIntegral_scheme_of_basis](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/AlgebraicGeometry/Grassmannian/AffineChart.lean#L681-L690) 及 OpenAI 的 [grassmannIncidenceScheme](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Grassmann/IncidenceScheme.lean#L28-L49) 是不同接口。仍缺商与子空间的统一、实复点与 Plücker 图相容、所取实际递归分量的不可约性和维数、特殊纤维的归属。

### Coordinate Reduction

以下两种约化是本次复核给出的实现选择，尚未形式化。

* **实内点。** 在 $Y_D$ 附近，从 $Y$ 的图标架连续选出两根投影生成 $D(Y)$。在 $Q=H/D(Y)$ 中，对 $x\in pY/D(Y)$ 考虑 $w\mapsto(\det[x,w,\overline L_i])_{i=1}^4$，其中每个 $\overline L_i$ 用两根基向量表示。在主稠密片，二维横截平面包含 $x$ 且落在此映射的核中，故秩至多 $2$。清分母后三阶子式恒等式延伸到整个图内的 $F$，只需先令 $x$ 取标架各投影。在无实横截线的实邻域，如有非零 $x$，核中另取独立的实 $w$ 即给实横截平面，矛盾。由此直接排除秩三和秩四。要证包含 $U$ 的整个族都在 $F$，可在 $t=0$ 用上面的 $V$ 与 $W'=\left(\begin{smallmatrix}1&1&1&1\\0&1&2&4\end{smallmatrix}\right)$。同一十二阶变分行列式为 $-128$，给出八维实开片，核心退化和多项式延拓给出全族。这样可避开整个复射影关联簇的形式化。
* **非正规性。** 在复见证 $Y_0$ 附近的同类商图中，把四块写成两坐标块和两个可逆映射的图。主开集上的横截线确定一个特征值，它是有理函数，满足系数在 $Y_0$ 正则的首一特征方程。对两个 $B_i$ 分别固定 $D$ 的基并取 $B_i/D$ 的提升 $b_1,b_2$，用 $z_j+s b_j$ 替换 $z_j$，$j=1,2$。两条曲线在 $s\ne0$ 时投影为相应的 $B_i$，在 $s=0$ 汇于 $Y_0$。选取 $D(Y)$ 时沿两条曲线保持 $D$，特征值恒为 $3/4$ 或 $2/3$。若局部环整闭，该有理函数须正则，不能有两个不同极限。实现时须证明特征值在选线的各非零坐标图上一致，两条曲线都落在真实分量内，且首一方程的系数分母在特殊点非零。

### Estimate

按[校准口径](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/calibration.md)估最终净新增 Lean 行数。原样复用的依赖不计，改写与接口适配计入。按 Owner 指定的 10,000 行折合 codex4 周额度 1% 换算，未测量实际用量。表中两个末项分别加在横截线定理、实正交象限和四层递归公共部分之上。

| 模块 | 主要待补内容 | 净增千行 | codex4 |
| --- | --- | ---: | ---: |
| 独立算术证书，另列 | 正子式与四墙 0.7–1.8，判别式及变分秩 0.8–2.2 | 1.5–4 | 0.15%–0.40% |
| 横截线定理 | 一般四块商图 1–3，特征线分类与退化 2–5 | 3–8 | 0.30%–0.80% |
| 实正交象限 | 同号展开和相邻操作 3–7，恢复、微分及局部像 5–13 | 8–20 | 0.80%–2.00% |
| 四层递归公共部分 | 实复图与闭包 6–15，实际子区域及符号条件 8–20，维数与不可约分量 8–20 | 22–55 | 2.20%–5.50% |
| A.1 额外部分 | 具体开族及无实补全 4–10，第三层两侧与八维开像 4–9，维数矛盾 1–3 | 9–22 | 0.90%–2.20% |
| A.2 额外部分 | 有理函数与局部环 5–14，曲线、整性与不延拓 7–18 | 12–32 | 1.20%–3.20% |

**可独立核验的几何两项合计 11–28 千行。** 公共部分连同这两项为 33–83 千行。计入必要证书后，A.1 的具体开族反例约 **42–105 千行（4.2%–10.5%）**，A.2 的一般正数据非正规性反例约 **45–115 千行（4.5%–11.5%）**，不重复加独立算术行。两项皆做约 54–137 千行。若把 A.1 也加强到每个正矩阵，另需核坐标与插值、紧性和一般微分，约 7–18 千行。以上估计以坐标法为准，风险主要在实复图的衔接和四次不可约边界识别。尚不含九维留数加强，亦未计入为 Comparator 完整定义任意维数有理形式、留数与定向递归的额外工程。后者仍需参照[原评估](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/partial-field.md#amplituhedron-6)单列，不能将 P1 必要条件测试写成已经解封的 P2。
