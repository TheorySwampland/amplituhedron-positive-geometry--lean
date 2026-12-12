# The singularity reaches the generic point of an actual boundary divisor

This strengthens the [four-wall counterexample](../proof.md). Continue to take the **original** irreducible divisors and relative-interior closures of Appendix A.1 even if one suspends the normality requirement. There is a nine-dimensional recursive variety $F_9$ with an actual eight-dimensional boundary component $F_8$ such that

$$
F_8\subseteq \operatorname{Sing}(F_9).
$$

The generic point of this component has two branches geometrically. Thus even the weaker property used to define residues in Appendix A.2, a dense open part of each divisor in the smooth locus of its parent, fails. All of this holds for every positive $Z$ of size $10\times8$.

All recursive regions are closed subsets of the initial image. For completeness that image is compact. The positive eight-plane $\operatorname{col} Z$ contains a positive four-plane. To lower the rank of a positive $r$-plane by one, contract its positive Plücker vector by $(1,-\epsilon,\epsilon^2,\ldots)$ for small $\epsilon>0$. For each $(r-1)$-index set the first contributing index is the least missing index $j$, whose insertion sign $(-1)^{j-1}$ cancels the sign in the covector. All resulting coordinates are positive for sufficiently small $\epsilon$. Iterate to obtain $ZQ$ with all ordered four-minors positive. Then $\det(CZQ)>0$ by Cauchy–Binet for every nonnegative source frame. This proves regularity on the compact source.

## 1. A local inverse at rank three

Use $E,U,H,p,L_i,P_i,v_i,\bar v_i,M$ from the main proof. Write $F_{12}=F$, and $F_{12,+}$ for the real region obtained there. A plus subscript denotes a **closed** region throughout this note. Take $x_i>0$. Inside the six-space with ordered basis

$$
z_1,\ z_2,\ v_1,\ v_2,\ v_3,\ v_4
$$

write a four-plane $Y$ as the kernel of

$$
[-c,\ d,\ -p_1,\ p_2,\ -p_3,\ p_4],
\qquad \Lambda=[c,\ d,\ p_1,\ p_2,\ p_3,\ p_4]\in \mathrm{Gr}(2,6).
\tag{1}
$$

The $p_i$ here are two-component columns. This is the usual sign-twisted annihilator. Complementary minors show that the four-plane in this basis is nonnegative exactly when $\Lambda$ is nonnegative. Expanding each $v_i$ to its two original rows with weights $(1,x_i)$ preserves nonnegativity. For $\Lambda>0$, projection to the four leaf coordinates is an isomorphism. Using the four identity columns as pivots gives exactly the strict parameters of §1 of the main proof. Hence this entire strict image belongs to $F_{12,+}$. Indeed the strict parameters form a connected set of smooth points on the same four-wall patch, and each of its four successive local faces continues in the same irreducible intersection component. Equivalently, the smooth locus of each prefix intersection is a disjoint union of open and closed pieces indexed by its irreducible components, and the connected strict parameter family stays in one piece.

Write $B=\langle\bar v_1,\ldots,\bar v_4\rangle$ and $J=pY$. For these $x_i$ we have
$$
B\cap L_i=\langle\bar v_i\rangle,\qquad B+L_i+L_j=H\quad(i\ne j).
\tag{2}
$$
These are the determinant tests in the main proof. When $\dim J=3$ and $J$ avoids $\bar v_2,\bar v_3$, the subspaces $J+L_i$ for $i=2,3$ both have dimension five and equal $B+L_i$. Hence
$$
B=(J+L_2)\cap(J+L_3).
\tag{3}
$$
The formula stays regular in a neighborhood in $F_{12}$, including points with $\dim J=4$. In fact all points of $F_{12}$ have a completion in $M$, so $\dim(J+L_i)\le5$ holds identically. The ranks five and the sum rank six are open conditions. The intersection in (3) must be the completion since it contains every completion. Extract $x_i$ from $B\cap L_i$ and then $\Lambda$ by (1). This gives a local algebraic isomorphism with the open parameter chart, using the nonvanishing minors for all the stated eliminations. The same inverse works at $\dim J=4$ under (2).

In this chart the real region is given locally by $\Lambda\ge0$. Here and below we need this assertion only near the strata specified in §2. The following argument excludes unwanted extra pieces.

* If a point in $F_{12,+}$ has $Y\cap U=0$, take any nonnegative source $V$ mapping to it. The four vanishing brackets and the same-sign expansion imply, for each $i$, a nonzero row in $V$ supported on $\{1,2\}\cup P_i$. No such row can be supported entirely on $\{1,2\}$. These four rows are independent by their disjoint nonzero leaf parts. Their leaf directions must be the recovered lines in (2), hence have the indicated ratios. Deleting the second column of each pair gives a nonnegative four-plane in the six-element basis, so $\Lambda\ge0$.
* In the smooth chart, $F_{12,+}$ is the closure of its relative interior, by the very definition as a closure of an open set. The equation $\det(c,d)=0$ for $Y\cap U\ne0$ has empty interior there. The necessity of $\Lambda\ge0$ follows by continuity. Conversely the nonnegative matrices used below are limits of strictly positive ones, so their images lie in the closed region. Indeed fix the directions $\theta_1<\cdots<\theta_4<\theta_1+\pi$ of $p_1,\ldots,p_4$. Nonzero $c,d$ must have angles in $[\theta_4-\pi,\theta_1]$ in weakly increasing order. Assign compatible angles to zero columns, separate the two angles in the open interval, and approximate any zero lengths by positive lengths.

## 2. The next three boundary steps

Keep $p_1,\ldots,p_4$ strictly positive as a two-by-four matrix. Order their directions in an open half-plane. Consider the successive strata shown here, always taking the closure of the indicated generic chart and its regularized real boundary region.

| Dimension | Generic condition in (1) |
| --- | --- |
| 12 | All ordered minors of $\Lambda$ are positive. |
| 11 | $c=\mu d$, $\mu>0$, and $[d,p_1,\ldots,p_4]$ is strictly positive. |
| 10 | $c=0$, and $[d,p_1,\ldots,p_4]$ is strictly positive. |
| 9 | $c=0$, $d=t p_1$, $t>0$. |

In all three lower rows, $J$ is the hyperplane of $B$ obtained by wedging $\sum_i(-1)^i p_i r_i$ with $d$, where $\sum r_i\bar v_i$ are the coordinates in $B$. Thus $J$ avoids $\bar v_2,\bar v_3$. Formula (3) applies, so the table describes genuine local target charts.

The first step is the ordinary wall $\det(c,d)=0$ with all other minors positive. Inside this wall $c=\mu d$ and the only new condition on the scalar is $\mu\ge0$, so $\mu=0$ is the second wall there. With $c=0$, the third is the ordinary wall $\det(d,p_1)=0$ with all other minors of the remaining five columns positive. These are one-sided local cuts, each of codimension one. The previous chart approaches each wall from its open side, and no other side can enter by §1. As in the main proof, each gives a boundary component in the sense of Appendix A.1. The irreducible complex closures in the table are unambiguous, since each is the image closure of an irreducible parameter space with the described open inverse.

## 3. A contraction of degree two on the next wall

In the last row write
$$
K=\ker[-p_1,p_2,-p_3,p_4]\in\mathrm{Gr}_{>0}(2,4),
\qquad v(K)=\left\{\sum r_i v_i:r\in K\right\}.
$$
Now
$$
Y(t)=\langle z_1,z_2+t v_1\rangle+v(K).
\tag{4}
$$
At $t=0$ we get a point of
$$
F_8=\{Y\in X:Y\supset U\}\simeq \mathrm{Gr}(2,H),\qquad
D=pY(0)=\bar v(K).
$$
For **each** strict choice of $(x_i,K)$, $Y(0)$ belongs to the Euclidean boundary of $F_{9,+}$ in $F_9(\mathbb R)$. Indeed $t>0$ approaches it inside the region. The map (4) is algebraic on the affine $t$-line, so its positive half determines the whole arc in the Zariski closure. The arc for $t<0$ lies in the complex closure's real locus but is excluded even from $F_{12,+}$ by the inverse (3) and the negative minors $\det(d,p_j)$ for $j>1$.

Here is a proof that these real points fill an open subset of $F_8(\mathbb R)$ and that the complex degree is two. Consider the incidence
$$
\mathcal T=\{(B,D):B\in M,\ D\in\mathrm{Gr}(2,B)\}.
$$
This is irreducible of dimension eight. Over $D$ its fiber is exactly the variety of common transversal lines to the four projected lines in $\mathbb P(H/D)$ whenever the $L_i$ project injectively. The explicit example in §3 of the main proof has four pairwise skew lines and two simple transversals. Indeed in those coordinates the last condition is the invariant-line equation of a two-by-two matrix with distinct eigenvalues. Pairwise complementarity and distinct eigenvalues are open conditions, and the same construction using the first two lines as coordinate factors computes the two transversals throughout that open set. Thus the projection is dominant and generically two-to-one.

A general point of $\mathcal T$ has $B$ spanned by the four lines in (2), with finite affine coordinates $x_i$, and $K$ uniquely recovered from $D\subset B$. All bad parameters omitted by this description have image of dimension at most seven. Hence the map $(x_i,K)\mapsto D$ is dominant of degree two, with invertible differential on a dense open set in characteristic zero. The strict real parameters form a nonempty Euclidean open set and meet this locus. The inverse function theorem gives the promised open set in the Euclidean boundary. Its irreducible closure $F_8$ has dimension eight, hence it is a divisor in the algebraic boundary of $F_{9,+}$.

## 4. Why the divisor lies in the singular locus

Take the irreducible closed graph $\Gamma_9\subset M\times F_9$ of the rational reconstruction (3) on $F_9$. It is proper and birational over $F_9$ and all its points satisfy $pY\subset B$. At a general $Y=p^{-1}(D)$ of $F_8$, the last condition leaves at most the two choices just computed. Both occur. For each, recover $x_i,K$ by the general parameter chart of $\mathcal T$, use (4) with $t\ne0$, and specialize $t$ to zero. All open conditions needed in (3) hold for the general parameters on both sheets.

On the graph, $B$ recovers the leaf parameters and then (1) recovers $\Lambda$, also at the two points over a general $D$. The conditions $c=0$ and $\det(d,p_1)=0$ extend to these neighborhoods from the dense graph. As $p_1\ne0$, the scalar $t$ and the plane $K$ are recovered regularly. Thus $(x_i,K,t)$ give smooth local coordinates there. By properness the map is finite over a neighborhood of a general point of $F_8$ after excluding the positive-dimensional fibers. Shrinking away from the closed image of the bad graph charts gives a finite birational map with normal source there, hence the local normalization. This proves the two-branch assertion.

The two-point fiber rules out normality at that point, in particular smoothness. Closedness of the singular locus gives $F_8\subseteq\operatorname{Sing}(F_9)$. One can also see the branches directly. Near a general $D$ the two local inverse choices of $(x_i,K)$ give smooth families (4), whose derivatives in the $t$ direction are represented by $\bar v_1\bmod D$ in $H/D$. The two directions are distinct since two common transversals for four general lines meet the first line at different points. More directly the two tangent vectors map in $N_{F_8/X}=\operatorname{Hom}(U,E/Y)$ to maps sending $z_1$ to zero and $z_2$ to the respective nonproportional vectors $\bar v_1\bmod D$. Together with the eight tangent dimensions of $F_8$ they give tangent dimension at least ten in $F_9$, another proof of singularity.

Thus the restriction of the smooth locus of the parent to this boundary divisor is **empty**. There is no dense smooth chart on which the ordinary right-hand logarithmic differential of Appendix A.3 can define its prescribed residue. Separating the branches would change the real and complex boundary pair used in the question. This conclusion does not require an assertion about any candidate BCFW form.
