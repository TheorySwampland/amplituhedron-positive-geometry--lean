# A relative interior of the wrong dimension

This is a second obstruction to [Atlas #6](../source.md) at $(k,n)=(4,10)$. It uses **only the real-set requirements** of [Arkani-Hamed–Bai–Lam v2, Appendix A.1](https://arxiv.org/abs/1703.04541v2) and the requirement (P1) of §2.1. It does not require normality, a definition of residues at singular divisors or a conjectural formula for the amplitude.

## Statement

For every positive $Z$, take the four walls of [the main proof](../proof.md) in order. Write $F_{13}$ for the third complex component, $F=F_{12}$ for the fourth, and $F_{13,+},F_+$ for their recursively assigned closed real regions. In addition to its smooth real twelve-dimensional patch, $F_+$ has a nonempty **relatively open** patch in $F(\mathbb R)$ of real dimension **eight**. More precisely, on a real open neighborhood of each point of this latter patch,
$$
F_+=F(\mathbb R)=\{Y\in X(\mathbb R):Y\supset U\}.
\tag{1}
$$
All equalities in (1) are local. The actual interior in $F(\mathbb R)$ therefore fails to be a real manifold of dimension twelve. This contradicts Appendix A.1. A rule that discards lower-dimensional open subsets of the real locus or takes interior only in its smooth part would change the prescribed operation.

We retain the notation $E,U,H,p,L_i,P_i,q_i,M,\Gamma$ from the main proof. In particular, $M$ is the four-dimensional variety of four-planes in $H$ meeting all four $L_i$.

## 1. How an eight-dimensional open patch can arise

For $D\in\mathrm{Gr}(2,H)$ put $Y_D=p^{-1}D$. Every such **complex** point belongs to $F$. Indeed, in $H/D$ of dimension four, finding $B\in M$ containing $D$ amounts to finding a two-plane meeting each projected two-plane $L_i$. A condition is automatic if $D\cap L_i\ne0$. Otherwise it is a hyperplane section in the Plücker $\mathbb P^5$. At most four such hyperplanes leave at least a projective line, which meets the Klein quadric over $\mathbb C$. Hence $Y_D\in\pi\Gamma=F$.

Over $\mathbb R$, consider the open condition
$$
\text{there is no real } B\in M \text{ containing }D .
\tag{2}
$$
It is open by compactness of the real projective incidence. When (2) holds, $Y_D$ has a neighborhood disjoint from the compact set $\pi(\Gamma(\mathbb R))$. But every real $Y\in F$ with $Y\not\supset U$ belongs to that set. To see this put $J=pY$. In rank four the completion is $J$ itself. In rank three an extension $B$ is determined by a line $B/J$ in $H/J$. For each $L_i$ disjoint from $J$ this line has to lie in $(J+L_i)/J$. Other conditions are automatic. An intersection of real linear subspaces having a nonzero complex vector has a nonzero real vector. Thus a real completion exists whenever a complex one exists in rank three. This proves the second equality in (1) near every $Y_D$ satisfying (2).

We must show that the **previous actual boundary** contains such $Y_D$ on an open set of $D$. Merely producing a complex incidence point with no real completion would not suffice.

## 2. A one-sided deformation in the third face

Use leaf vectors
$$
v_i=\lambda_i z_{2i+1}+\mu_i z_{2i+2},\qquad \lambda_i,\mu_i>0 .
$$
Positive rescaling of each leaf can be absorbed by a positive diagonal change of the corresponding core coordinate. Write $G$ for a strictly positive four-plane in six coordinates. As in [the local inverse note](divisor.md), use $G$ in the basis $z_1,z_2,v_1,\ldots,v_4$. This is precisely the strict four-wall family in the main proof. Now add $t$ times column 9 of the expanded source to column 8. It replaces $v_4$ by
$$
v_4(t)=v_4+t\lambda_4 z_8 ,
\tag{3}
$$
leaving the other three leaf vectors unchanged. Write $v_i(t)=v_i$ for $i\le3$. This is the fourth wall-opening operation there.

For fixed positive leaf directions, all sufficiently small $t>0$ give points of $F_{13,+}$ **uniformly over the strict cores $G$**. Here are details that allow the core to approach the boundary while $t$ stays fixed.

* Put $B_t=\langle p v_i(t):1\le i\le4\rangle$. Normalize $\lambda_i=1$ temporarily. For $t$ near zero, $B_t\cap L_i=\langle p v_i\rangle$ for $i=1,2,3$, and
  $$
  B_t\cap\langle pz_8,pz_9,pz_{10}\rangle=\langle p v_4(t)\rangle .
  $$
  At zero the first three statements were proved in the main proof. For the last, adjoining $p z_8$ and $L_4$ to $p v_1,p v_2,p v_3$ gives a basis by positivity of the ordered determinants. These rank conditions in fact hold for all $t$. The new term in (3) belongs to $L_3$ modulo $U$, so the direct basis tests with $(L_1,L_3)$ and $(L_2,L_3)$ still hold, and adjoining the last three-space to the first three vectors always gives $H$. The nonzero four-leaf minor of $G$ gives $pY=B_t$. These lines recover the four ratios $\mu_i/\lambda_i$ and $t$ regularly, and $Y$ recovers $G$ in the resulting six-space. The image therefore has rank thirteen, independently of $G$.
* On this family $q_1=q_2=q_3=0$ and $q_4>0$ for $t>0$. The denominator remains nonzero, for example using columns $1,2,7,9$. Use the first three elementary operations of the main proof as additional coordinates, before the fourth operation. The functions $q_i$ for $i\le3$ still have factors $t_i$ with strictly positive first coefficients at $t_1=t_2=t_3=0$. Indeed the positive witness minors in the main proof are retained under the fourth adjacent addition, which only adds nonnegative terms. With positive diagonal rescalings the same witnesses have positive coefficients. This proves a local three-wall orthant at each point with small $t>0$, just as in the main proof.
* For each fixed strict core these orthants continue the same prefix from $t=0$, by connectedness of the short interval and smoothness of all prefix intersections. Consequently the opened points lie in the same third recursive pair. Bounds on $t$ used above come only from the leaf rank tests and hold on an open neighborhood of the chosen leaf directions.

Now let $K\in\mathrm{Gr}_{>0}(2,4)$ have a representative with columns $w_i\in\mathbb R^2$. Let $G$ limit to the direct sum of the first two coordinate axes and $K$. This is a limit of strict cores, for example by shrinking the first two columns of the positive sign-twisted dual in (1) of [the local inverse note](divisor.md) to zero. For this, take the sign-twisted dual of $K$ as the last four columns in that two-row matrix and insert two strictly earlier directions in the same open half-plane before shrinking. The limiting point $Y_{D_t}$ belongs to the closed region $F_{13,+}$, where
$$
D_t=\operatorname{im}\left(u\longmapsto\sum_{i=1}^4 p v_i(t)\, w_i^{\mathsf T}u\right)\subset B_t .
\tag{4}
$$
The denominator of $q_4$ is nonzero there. Indeed the limiting source still has a positive minor on columns $1,2,7,9$.

In fact $Y_{D_t}\in\partial F_{13,+}$. For fixed leaf parameters and $t>0$ as above, the entire complex $\mathrm{Gr}(4,p^{-1}B_t)$ lies in $F_{13}$ since the strict real cores are Zariski dense there. We have $B_t\cap L_4=0$ by $q_4>0$ on the strict family. Take lifts $d_1,d_2$ of a basis of $D_t$, and $b_1,b_2$ of a complementary basis in $B_t$. The planes with rows
$$
z_1+\epsilon b_1,\quad z_2\pm\epsilon b_2,\quad d_1,\quad d_2
$$
belong to $F_{13}(\mathbb R)$ and approach $Y_{D_t}$. The numerator of $q_4$ has opposite nonzero signs for the two choices, since modulo $U$ it is, up to a fixed nonzero factor, $\pm\epsilon^2$ times a determinant of bases of $B_t$ and $L_4$. The denominator keeps its sign. One arc is excluded by positivity. This proves the boundary assertion without supposing that $F_{13}$ is smooth there.

## 3. Choice of a real side with no real completion

We give the calculation for arbitrary positive external data. Let $N$ be the two-dimensional kernel of the map from eight leaf coefficients to $H$ using the projected last eight rows of $Z$. The ordered maximal minors of these rows are positive, by adjoining $z_1,z_2$. Complementary minors imply that the coordinate functionals on $N$, after alternating sign changes, form a positive rank-two configuration. In a suitable basis their values on $(a,b)$ are
$$
(-1)^{j-1}\alpha_j (b-s_j a),\qquad
\alpha_j>0,\qquad s_1<\cdots<s_8,\qquad 1\le j\le8 .
\tag{5}
$$
Indeed the first and last corrected columns bound an angular interval of length less than $\pi$ containing all others. Choose the second component strictly positive on this interval. Positivity of ordered determinants then orders the negatives of the first-to-second component ratios.

Let $R_i:N\to\mathbb R^2$ be the pair of coordinate functionals numbered $2i-1,2i$ in (5). Each is invertible with
$$
\det R_i=\alpha_{2i-1}\alpha_{2i}(s_{2i-1}-s_{2i})<0 .
$$
Use these identifications to write $H=N^4/\operatorname{diag}(N)$, with the four factors mapping to the $L_i$. Choose
$$
r_i=(1,y_i)^{\mathsf T},\quad s_{2i-1}<y_i<s_{2i},\quad
(\lambda_i,\mu_i)^{\mathsf T}=R_i r_i,\quad
w_i=c_i r_i,\qquad (c_1,c_2,c_3,c_4)=(2,1,1,1).
\tag{6}
$$
All leaf weights are positive and all ordered minors of $K$ are positive. In the four factors the lift of (4) has matrices
$$
A_i(t)=r_i w_i^{\mathsf T}\quad(i\ne3),\qquad
A_3(t)=r_3 w_3^{\mathsf T}+t\lambda_4 R_3^{-1}e_2 w_4^{\mathsf T},
\tag{7}
$$
where $e_2=(0,1)^{\mathsf T}$. In particular
$$
\det A_3(t)=t\gamma,\qquad
\gamma=\frac{\lambda_3\lambda_4\det[w_3,w_4]}{\det R_3}<0 .
\tag{8}
$$

### 3.1. Control at zero

Any other lift of the same framed two-plane differs by one common two-by-two matrix $M_0$ in all four factors. A completion spanned by four independent selected lines requires
$$
\det(A_i(t)+M_0)=0\quad(1\le i\le4).
\tag{9}
$$
At $t=0$ these equations are $\det M_0+c_i P_{M_0}(y_i)=0$, where
$$
P_{M_0}(y)=(1,y)\operatorname{adj}(M_0)(1,y)^{\mathsf T}.
$$
For a polynomial $P$ of degree at most two, $(c_iP(y_i))_i$ cannot be a nonzero constant vector. Equality at $i=2,3,4$ forces $P$ constant and $c_1=2$ then excludes it. Thus $\det M_0=0$ and $P_{M_0}=0$. The latter makes $M_0$ skew-symmetric, so $M_0=0$ even over $\mathbb C$.

There is no missing dependent selection at $D_0$. Four selected lines in the four factors are dependent after projection precisely when they all come from one line $\langle r\rangle\subset N$. They then span a three-space $B_r$. If a four-plane contained both $B_r$ and $D_0$, their intersection would be nonzero. For some $u\ne0$ all four numbers
$$
c_i\det(r,r_i)\, r_i^{\mathsf T}u
$$
would be equal, by lifting a shared vector modulo the diagonal. The polynomial $\det(r,(1,y)^{\mathsf T})(1,y)u$ is nonzero of degree at most two. The preceding constant-vector argument and the four distinct $y_i$ make this impossible.

Consequently any sequence of real completions as $t\to0$ has a subsequence with an independent limiting choice of four lines. Indeed the incidence retaining $B$ and one line in each $B\cap L_i$ is projective. Lifting $D_t$ through the direct sum of the selected lines is continuous at such a limit, so (9) would have real solutions $M_0\to0$ on that subsequence.

### 3.2. Sign of the perturbation

Define
$$
a_i=\frac{1}{c_i\prod_{j\ne i}(y_i-y_j)},\qquad A=\sum_i a_i .
$$
Then $a_3<0$ and $A>0$. In fact replacing every $c_i$ by one would give sum zero, by Lagrange interpolation, and (6) halves just the negative first term. Also $\sum_i a_i c_iP(y_i)=0$ for all polynomials of degree at most two, by the coefficient of $y^3$ in the interpolation formula.

Expanding (9) and taking this weighted sum gives
$$
A\det M_0 + t a_3 \big(\gamma+L(M_0)\big)=0 ,
\tag{10}
$$
where $L$ is a fixed linear functional from the perturbation in (7). Near $M_0=0$, (8) and $a_3<0$ force $\det M_0\le -b t$ for a fixed $b>0$ and $t>0$ small. They also give $|\det M_0|=O(t)$. The three unchanged equations imply $P_{M_0}(y_i)=O(t)$ for $i=1,2,4$, hence every coefficient of $P_{M_0}$ is $O(t)$. Equivalently $M_0=S+\xi\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ with $S$ symmetric of size $O(t)$. Over the reals
$$
\det M_0=\det S+\xi^2\ge -C t^2 ,
$$
a contradiction. By §3.1 this proves (2) for (4)–(6) at all sufficiently small positive $t$.

## 4. Openness and the ABL interior

Condition (2) is open. Near (6) use the representatives $(\lambda_i,\mu_i)^{\mathsf T}=R_i(1,y_i)^{\mathsf T}$, now varying the $y_i$ and $K$ independently. Thus an open set of parameters $(y_i,K,t)$ with $t>0$ gives points of $\partial F_{13,+}$ having no real completion. Its image contains a nonempty Euclidean open subset of $\mathrm{Gr}(2,H)(\mathbb R)$. For one proof, the algebraic map (4) is dominant already at $t=0$, by the degree-two computation in [§3 of the local inverse note](divisor.md). The rank-eight open set of parameters meets every real open set.

Here is an independent differential check. Before taking the frame quotient, the variations of $y_i,w_i$ at (6) span the four rank-one matrix tangent spaces in (7), of total dimension twelve. Indeed a nonzero rank-one factorization with first component of $r_i$ fixed at one gives smooth local coordinates. In passing to $H$, the kernel consists of the common matrices $M_0$ with $P_{M_0}=0$, of dimension one. Thus the frame map has rank eleven. The functional on perturbations $(T_i)_i$ given by $\sum_i a_i\,d(\det)_{A_i(0)}(T_i)$ kills the four tangent spaces and the common shifts. It takes value $a_3\gamma\ne0$ on the additional $t$ derivative. This gives rank twelve, hence rank eight after passing from frames to planes. The rank remains full at small positive $t$. The submersion theorem gives the claimed open subset.

By §1, on this open set the real locus $F(\mathbb R)$ has no other local points besides the eight-dimensional locus of $Y_D$. So the set is open **in $F(\mathbb R)$ itself**. It lies in $F(\mathbb R)\cap\partial F_{13,+}$. The operation of taking interior in $F(\mathbb R)$ and then closure retains it, proving (1). At such points the interior has local dimension eight. At the four-wall patch it has local dimension twelve. Appendix A.1 requires an oriented real manifold of the latter dimension throughout the interior. This is impossible. $\square$

The mechanism is a change in real fibers. At $t=0$ in (6) the two solutions of the transversal problem coincide. Indeed $D_0\cap (L_i+L_j)=0$ for $i\ne j$, since the two remaining blocks would have to give $A_l(0)u=A_m(0)u$, impossible for $u\ne0$ by independence of both pairs $r_l,r_m$ and $w_l,w_m$. Thus the projected lines are pairwise skew. The unique invariant line of the resulting two-by-two problem is a double root. Opening only the fourth wall moves the two-plane $D$ to the side with complex conjugate solutions. This calculation uses a real open set of actual boundary values, independently of the normality argument or any choice of canonical form.
