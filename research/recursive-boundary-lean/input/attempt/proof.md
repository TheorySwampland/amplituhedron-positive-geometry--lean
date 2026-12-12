# A nonnormal recursive boundary of the tree amplituhedron

## Theorem

For **every** real $10\times 8$ matrix $Z$ with positive ordered maximal minors, the tree amplituhedron $\mathcal A_{10,4,4}(Z)$ has a twelve-dimensional fourth recursive boundary whose irreducible complex ambient variety is not normal. Consequently [Atlas #6](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/06-tree-amplituhedron-positive-geometry.md) is **false** with the usual assumptions of [Arkani-Hamed–Bai–Lam, v2](https://arxiv.org/abs/1703.04541v2), §2.1 and Appendix A. No choice of orientation remedies this obstruction.

Here the convention matters. In §2.1 (printed pp. 5–6) the definition incorporates the assumptions of Appendix A and (P1) applies the definition recursively. Appendix A.2 (p. 103) states the standing normality assumption. In §5.3 (p. 15) the authors apply it to a boundary curve and explicitly identify §5.3.1 as relaxing that requirement. See also [Lam, §7, Definition 7.1 and Conjecture 7.3](https://arxiv.org/abs/2509.25372). An independent [real-interior argument](work/real-interior.md) contradicts Appendix A.1 even if the normality requirement is dropped. A.2 envisages generalizations. The argument below addresses the stated convention and by itself says nothing against a recursion on modified spaces such as normalizations. The [further descent](work/divisor.md) exhibits the problem even with the weaker requirement that the parent be smooth at the generic point of each actual boundary divisor.

## 1. Four physical walls form a real orthant

Write $E=\mathbb C^8$, $z_j=Z_j$, $U=\langle z_1,z_2\rangle$, $H=E/U$, and $p:E\to H$. Use the real forms when discussing positivity. Put

$$
P_i=(2i+1,2i+2),\qquad L_i=\langle p(z_{2i+1}),p(z_{2i+2})\rangle,\qquad 1\le i\le4 .
$$

Any three $L_i$ sum directly to $H$, since adjoining $z_1,z_2$ gives eight independent rows. On $X=\mathrm{Gr}(4,E)$ use the four functions

$$
q_i(Y)=\frac{\det[Y; z_1;z_2; Z_{P_i}]}{\det[Y; z_3;z_4;z_5;z_6]} .
$$

A frame of $Y$ is used in both determinants. Wherever the denominator is nonzero on the amplituhedron, all $q_i\ge0$. Indeed with $Y=CZ$ in a nonnegative source frame, each determinant expands as a sum of $\Delta_T(C)\Delta_{T\cup I}(Z)$ over four-sets $T$ disjoint from its displayed four-set $I$. The ordering signs are positive because $I$ consists of two adjacent pairs.

Take the source matrix $C$ with row $i$ given by

$$
(-1)^{i-1}(a_i,b_i)\ \text{on columns }1,2,\qquad
(1,x_i)\ \text{on }P_i,\qquad 0\ \text{elsewhere},
$$

where $a_i,x_i>0$ and $b_1/a_1>b_2/a_2>b_3/a_3>b_4/a_4>0$. Its twelve parameters vary freely in an open set. A maximal minor using both columns of any $P_i$ vanishes. All others are positive. With no central column this follows from the identity columns and positive weights. With one central column the Laplace sign cancels $(-1)^{i-1}$ for the missing index $i$. With both central columns and missing indices $i<j$ the signed factor is $b_i a_j-a_i b_j>0$. In particular the denominator above is positive using $T=\{1,2,7,9\}$. All four numerators vanish because row $i$ is supported on $\{1,2\}\cup P_i$.

Put $v_i=z_{2i+1}+x_i z_{2i+2}$ and $\bar v_i=p(v_i)$. For distinct $i,j$ and remaining indices $l,m$, the six vectors comprising the two bases of $L_i,L_j$ and $\bar v_l,\bar v_m$ are independent. Adjoin $z_1,z_2$ and expand the determinant in label order to get a positive sum. Thus $B=p(Y)$ has dimension four and $B\cap L_i=\langle\bar v_i\rangle$ for every $i$. These lines recover $x_i$, and the unique lift of $\bar v_i$ to $Y$ recovers $a_i,b_i$ by subtracting $v_i$. For a direct rank check, if $\dot Y=0$, the derivative of each spanning row belongs to $Y$. Projecting gives $\dot x_i p(z_{2i+2})\in B\cap L_i$, so $\dot x_i=0$. Then $Y\cap U=0$ gives $\dot a_i=\dot b_i=0$. Thus the twelve-parameter image has differential rank twelve.

Open the four walls by elementary column operations. For $i=1,2,3,4$ in that order, add $t_i$ times column $s_i$ to column $d_i$, with

$$
(s_1,d_1)=(4,5),\quad (s_2,d_2)=(5,4),\quad
(s_3,d_3)=(8,9),\quad (s_4,d_4)=(9,8).
$$

For $t_i\ge0$ these operations preserve all minor inequalities since the columns are adjacent. When $t_i=0$, row $i$ is still supported on $\{1,2\}\cup P_i$ regardless of the other three parameters. So in this chart $q_i=t_i h_i$ with $h_i$ smooth. At $t=0$, $h_i>0$. Indeed, with only operation $i$ switched on, take both columns of the receiving pair and one column from each of the two uninvolved pairs in the numerator expansion. For the four respective operations take $T=5679,3479,359(10),3578$, where $(10)$ is the last label. The four linear coefficients in the source minors are $x_1x_2,1,x_3x_4,1$ respectively, and all other terms have nonnegative coefficients.

The twelve original derivatives lie in the kernel of $dq$ and the four new ones map onto its four coordinate directions. The real inverse function theorem now gives local coordinates of dimension sixteen. Shrink so that all $h_i>0$. The nonnegative orthant is attained, and the inequalities $q_i\ge0$ exclude every other point. Thus the **actual** amplituhedron in this neighborhood is exactly $t_1,t_2,t_3,t_4\ge0$ times an open twelve-dimensional set.

## 2. Which complex variety occurs in the recursion

Use the walls in order $1,2,3,4$. After $j$ steps the local closed region is the corresponding coordinate face, with $t_1=\cdots=t_j=0$ and the other wall coordinates nonnegative. To see this, assume the previous steps have been taken. The new wall with all remaining inequalities strict is relatively open in the smooth real locus of the next intersection and lies in the Euclidean boundary of its parent. Its Zariski closure is the irreducible component through the patch, since the differentials of the $q_i$ are independent there. It has codimension one in that parent. The full Euclidean boundary lies in a proper algebraic subset of the parent. In each affine chart express the semialgebraic region by finitely many polynomial sign conditions. After discarding identically vanishing polynomials, all signs are locally constant off a finite union of proper hypersurfaces. The same argument in a finite chart cover gives the assertion. Thus this closure is a component of the algebraic boundary. The closure of the relative interior prescribed in Appendix A.1 keeps the entire local coordinate face. It cannot add anything outside the closed parent. Shrinking the neighborhood is harmless at each step.

All strict choices of the original twelve parameters in §1 at $t_1=t_2=t_3=t_4=0$ belong to these same four successive components. The parameter set is connected, and at every such point each prefix intersection is smooth, with a unique component through the point. The same local orthant argument works throughout.

It remains to identify the irreducible closure $F$ at the fourth step. Consider the reduced variety

$$
M=\{B\in\mathrm{Gr}(4,H):\dim(B\cap L_i)\ge1\text{ for }i=1,2,3,4\}.
$$

**Claim.** $M$ is irreducible of dimension four. Indeed, choose a line $\ell_i$ in each $L_i$. Independent choices span a unique $B$, and the choices form an open subset of $(\mathbb P^1)^4$. The preceding positive example recovers all four lines, so this gives an irreducible four-dimensional closure. To count dependent choices, put $R=\ker(\bigoplus_i L_i\to H)$ for the summation map. It has dimension two, and each projection $R\to L_i$ is an isomorphism by the three-block direct sum property. A dependence therefore comes from a point of $\mathbb P(R)$, and the four chosen lines span dimension three. The choices of $B$ containing that span form a $\mathbb P^2$. The resulting locus has dimension at most three. Every irreducible component of $M$ has dimension at least four, being cut out by four Schubert equations in the eight-dimensional Grassmannian. This proves the claim.

There is also a direct check that all dependent choices belong to the same closure. In the coordinates of §3 they come from a common line $\langle e\rangle\subset A$. Extend $e$ to a basis $e,f$. Such a $B$ is the sum of the three coordinate copies of $\langle e\rangle$ and a line through $(c_1 f,c_2 f,c_3 f)$ with $(c_1,c_2,c_3)\ne0$. Keep the diagonal line through $(e,e,e)$ fixed and use $e+t c_i f$ in the $i$-th coordinate copy. For $t\ne0$ the four vectors are independent and the sum of the first three minus the diagonal vector is $t(c_1 f,c_2 f,c_3 f)$. Their span limits to $B$.

Form the incidence variety and its projection

$$
\Gamma=\{(B,Y): B\in M,\quad Y\in\mathrm{Gr}(4,p^{-1}B)\}
 \xrightarrow{\ \pi\ } X,\qquad (B,Y)\mapsto Y .
$$

This is an irreducible projective Grassmann bundle over $M$ with fiber $\mathrm{Gr}(4,6)$, hence of dimension twelve. On the nonempty open set $Y\cap U=0$ the inverse on the image is given by $B=p(Y)$. The image is closed, contains the real twelve-dimensional patch of §1 and has complex dimension twelve. Therefore $\pi(\Gamma)=F$, and $\pi:\Gamma\to F$ is proper and birational. In particular we have selected an actual recursive component, without assuming that the entire four-equation intersection is irreducible.

## 3. A disconnected fiber

Choose an identification $H=A\oplus A\oplus A$, $\dim A=2$, in which $L_1,L_2,L_3$ are the three coordinate copies and $L_4$ is the diagonal. This is possible because each coordinate projection of $L_4$ is an isomorphism. In a basis of $A$ put $N=\operatorname{diag}(3,4)$ and define

$$
g:H\longrightarrow A\oplus A,\qquad
g(a,b,c)=(b-2a,c-Na),\qquad D=\ker g,\qquad Y_0=p^{-1}(D).
$$

Then $\dim D=2$ and $\dim Y_0=4$. A point of $\pi^{-1}(Y_0)$ is exactly a $B\in M$ containing $D$. Each $L_i$ maps injectively under $g$. Thus $B/D$ is a two-plane in $A\oplus A$ meeting each of

$$
A\oplus0,\qquad 0\oplus A,\qquad
\operatorname{graph}(N/2),\qquad \operatorname{graph}(N-I).
$$

Meeting the first two forces $B/D=\ell\oplus m$ for lines $\ell,m\subset A$. The last two give $m=(N/2)\ell=(N-I)\ell$. The diagonal entries of $(N-I)^{-1}N/2$ are $3/4$ and $2/3$. Its only invariant lines are the two coordinate axes. There are exactly two distinct points of the fiber. In particular $Y_0\in F$ and this fiber is disconnected.

A proper birational morphism from an integral variety onto a normal variety has connected fibers, by Stein factorization (equivalently the connectedness consequence of Zariski's main theorem). One may also normalize $\Gamma$ first, as the finite surjective normalization cannot connect the preimages of two separated points. Therefore **$F$ is not normal**. The argument needs no positivity of $Y_0$ because the assumption in Appendix A.2 concerns the entire complex variety.

For fixed $(k,n)=(4,10)$ this works for every positive $Z$. Such matrices contain a nonempty Euclidean open set, for example around a Vandermonde matrix on strictly increasing real parameters. Every nonempty real Zariski-open subset of the matrix space meets this set. Hence the proposed exceptional algebraic locus cannot remove the counterexample. $\square$
