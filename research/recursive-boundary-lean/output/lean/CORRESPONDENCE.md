# The four-wall obstruction and its projective formulation

This note explains the statement tested by the Lean source. It also records the mathematical passage from the published definition to that test. For the build status of individual declarations, see the unit's [verification record](../../work/STATE.md). A file name or a declaration in this note does not imply a successful kernel check.

## Projective statement

The principal entry point is [Atlas6](Boundary/Atlas6.lean). Fix $k=4$ and $n=10$. The hypothesis excluded by [no_generic_open](audit/Atlas6.txt#L369-L377) is that some nonempty real Zariski open set works for every positive matrix belonging to it. The witness is an ordinary open neighborhood in $\mathbb R^{80}$ consisting entirely of counterexamples. A nonzero real polynomial cannot vanish throughout this neighborhood. Consequently the neighborhood meets every proposed open set.

[A1](Boundary/A1.lean) represents a real region in the quotient topology of full-rank frames. For a complex projective subvariety the real points include all real ratios of its Plücker coordinates. Each descendant must retain a closed, nonempty region characterized by finitely many homogeneous conditions on the increasing minor labels. A single choice of nonzero real scale must serve the entire conjunction of sign conditions, as in §2.1. The region equals the closure of its interior in the whole real locus. Forgetting the orientation of the open real manifold gives an atlas modeled on Euclidean space of the complex dimension.

Form the difference of the region and this interior, then take the common zeros of all homogeneous polynomials vanishing there. [The successor rule](audit/Atlas6.lean#L13-L21) quantifies over every irreducible component of this closure of dimension one less than the parent. On each such child take the closure of the interior of its real intersection with the difference. Both operations use the child's entire real subspace. At dimension zero the test retains the single complex point and its full real region. This is the consequence of §2.1 and P1 used here. No assertion of normality, choice of orientation or definition of a residue enters this implication.

[MinorAction](Boundary/MinorAction.lean) uses the Cauchy–Binet identity to transport every homogeneous polynomial through a change of ambient basis. [BasisAction](Boundary/BasisAction.lean) preserves components and the global Krull dimension. [BasisTransport](Boundary/BasisTransport.lean) checks the full real loci, actual boundaries and induced regions at every depth. Thus choosing the first eight rows of $Z$ as a basis occurs entirely in the proof. The fixed-coordinate test has no basis parameter.

## Affine statement

Write $G=\mathrm{Gr}_{\mathbb C}(k,k+4)$ and $A_Z=\{\operatorname{rowspan}(CZ):\operatorname{rowspan}(C)\in\mathrm{Gr}_{\ge0}(k,n)\}$. A graph chart on $G$ is given by a real basis $B$ and a placement $e$ of the pivot and free columns. Let $S$ consist of the real $k\times4$ coordinates $y$ for which the ordered frame $[I_k\ y]_e B$ and $CZ$ have the same row span for some full-rank nonnegative source frame $C$. Thus changing the representative of the target, including reversing its orientation as a frame, cannot change $S$.

[The chart test](Boundary/Necessary.lean) is a consequence of [Arkani-Hamed, Bai and Lam, v2, §2.1 and Appendix A.1](https://arxiv.org/abs/1703.04541v2). It asks that in every such chart the zero prime and $S$ satisfy the following local requirements in dimension $4k$. Apply the rule at every descendant.

* For a complex prime $P\subset\mathbb C[y]$, its dimension is its coheight in the prime spectrum. Let $V_P$ be the set of **all** real points of its zero locus. The region $S\subseteq V_P$ is closed, is determined by finitely many real polynomial signs, and equals the closure of $I=\operatorname{int}_{V_P} S$. The subspace $I$ must admit an atlas of charts in $\mathbb R^{\dim P}$.
* For positive dimension, take the ideal of all complex polynomials vanishing on $D=S\setminus I$. For every minimal prime $Q$ over this ideal with $\dim Q+1=\dim P$, take as the next region the closure in $V_Q$ of $\operatorname{int}_{V_Q}(V_Q\cap D)$, and repeat.

The [formal definitions](Boundary/Affine.lean) allow an empty trace on a particular chart. They discard the orientations, normality assumption, canonical forms and residue identities. Any contradiction to these requirements therefore precedes P2. This file does not propose a substitute definition of positive geometry.

## Why restriction to a chart is legitimate

An affine graph chart is the nonvanishing locus of one Plücker coordinate. Single-column replacements, with their ordering signs, give the coordinates as Plücker ratios. In the other direction, the minors of a graph frame are polynomials. This is a Zariski open immersion over the reals and an open embedding for the ordinary topology on real points.

For an open set $O$, closure in $O$ of $O\cap D$ equals $O\cap\overline D$. The corresponding assertion for interiors holds as well. Apply these observations first to the real relative interior, then to the complex Zariski closure, and finally to the real interior and closure on the child. Equivalently, a polynomial vanishing on the portion of $D$ seen in the chart can be homogenized using the pivot minor and multiplied once more by that minor. It then vanishes also over the omitted divisor.

The irreducible components of the restricted algebraic boundary are exactly the nonempty restrictions of global components. Indeed each such intersection is irreducible and dense in the component. Containment between two intersections would persist upon taking closure. Conversely, taking the closure of a local component gives an irreducible subset of the global boundary and hence a subset of a global component. Maximality gives the asserted correspondence. Nonempty open parts of irreducible varieties have the same function field, hence the same dimension. In an affine chart this is the Krull dimension of the coordinate ring, or equivalently the coheight of the defining prime.

Finally a homogeneous sign description on projective space reduces to finitely many affine signs. In each conjunction, the sign of the scaling of the real representative must be chosen consistently for every polynomial. The two choices suffice. The restriction of an oriented manifold to an open subset is a manifold and the graph chart transports its atlas. Induction on dimension now gives the chart test for every positive geometry. This paragraph and the preceding three describe the mathematical interface to the original definition. For the actual direction used in Lean, [ProjectiveComponent](Boundary/ProjectiveComponent.lean) lifts a local minimal prime and [Global](Boundary/Global.lean) verifies the dimension through chains of irreducible closed subsets. The latter argument chooses a common chart through the least member of a chain to get an upper bound and takes projective closures of affine chains for the lower bound. [The audit](audit/Global.txt#L265-L317) records the precise restriction statements. A later [separate coordinate formulation](../projection/CANONICAL.md) also implements orientations and P2 and derives the negative statement from the real test.

## Where the proof uses the real image

| Manuscript step | Lean source | Exact issue |
| --- | --- | --- |
| §1, generic quantifier | [Generic](Boundary/Generic.lean), [Sample](Boundary/Sample.lean), [Normalize](Boundary/Normalize.lean) | Ordered minors, all 80 external entries and real polynomial zero sets |
| §2.1, signs and orthant | [Bracket](Boundary/Bracket.lean), [Factor](Boundary/Factor.lean), [RowOrthant](Boundary/RowOrthant.lean) | An inequality for every nonnegative preimage, with a realizing preimage on the allowed side |
| §2.2, actual components | [Continuation](Boundary/Continuation.lean), [Sign](Boundary/Sign.lean), [Flag](Boundary/Flag.lean), [Orthant](Boundary/Orthant.lean), [FourStep](Boundary/FourStep.lean) | Prime ideals, dimensions, maximality in the closure of the real boundary and preservation by relative interior |
| §3, rank drop | [RankDrop](Boundary/RankDrop.lean), [Extension](Boundary/Extension.lean), [LeafRow](Boundary/LeafRow.lean) | Polynomial equations that remain valid when a real transversal is lost |
| §4, approaching a parent boundary | [CoreLimit](Boundary/CoreLimit.lean), [CenterChart](Boundary/CenterChart.lean), [Opposite](Boundary/Opposite.lean) | Both an inside limit and an excluded real sequence in the same complex parent |
| §5, two open images | [Reach](Boundary/Reach.lean), [ClosedLeaf](Boundary/ClosedLeaf.lean), [ClosedData](Boundary/ClosedData.lean) | Different plane coordinates at the same positive external data |
| §5.3, obstruction | [Separation](Boundary/Separation.lean), [LocalDimension](Boundary/LocalDimension.lean), [Defect](Boundary/Defect.lean) | Relative openness in the full child locus and absence of a twelve-dimensional local chart |
| Atlas statement | [AtlasChart](Boundary/AtlasChart.lean), [Main](Boundary/Main.lean) | Transfer from the normalized coordinates to the original matrix, then to every nonempty real Zariski open set |

### Independent row coordinates

Use labels $1,2,7,8$ as pivots after normalizing the leading block of $Z$. The four elementary adjacent additions preserve nonnegative maximal minors. Their paired cross terms can be absorbed into the independent coefficients of the rows by rescaling rows two and four by positive factors. In each row one coefficient is fixed at one. The fixed labels are $3,6,7,10$, respectively. The four variable labels are $1,2,4,5$ in the first two rows and $1,2,8,9$ in the last two.

Write the fixed part of row $i$ as $(b_{P,i},b_{F,i})$ and the four directions in that row as matrices $(L_{P,i},L_{F,i})$, in pivot and free blocks. If $Y$ denotes the graph matrix of the resulting plane, the row parameters $u_i$ satisfy
$$
u_i(L_{F,i}-L_{P,i}Y)=b_{P,i}Y-b_{F,i}.
$$
The pivot and the two distinct systems above are nonsingular exactly where the corresponding brackets $3456,1245,1289$ are nonzero. All three have positive witnesses on the closed sector of strict core parameters. This gives a rational inverse on an open domain, avoiding a differential-rank computation at a single point.

### Prime ideals and the actual recursion

Freeze the coordinates indexed by $J$ at their corner values. Let $P_J$ be the complex equations of the real image of that slice. A complex polynomial vanishing on a nonempty relatively open patch vanishes on the whole rational image of the slice. Join a point of the patch to any other allowed point by an affine line. Clear denominators separately in the real and imaginary parts of the pullback. The resulting polynomials vanish in an interval and hence at the other endpoint, even if a pole separates the endpoints. This also proves primeness by considering a patch on which one factor of a product is nonzero.

Every inverse coordinate fixed on the slice remains fixed on the chart of its complex closure, by clearing its denominator. Freezing another coordinate therefore strictly enlarges the prime ideal. The unused coordinates give a flag of length $16-|J|$ above $P_J$. Together with the flag below it and the dimension of the polynomial ring, this proves the expected dimension. There is no assertion that the simultaneous vanishing locus of all four brackets is irreducible.

Moving the next coordinate slightly to the negative side stays in the parent's real locus while violating an inequality necessary for every source. A point of the corresponding closed coordinate face thus lies in the actual parent boundary. Its relatively open part has the prescribed complex closure. The boundary of a semialgebraic region in an irreducible parent lies on a proper algebraic subset, by multiplying the sign polynomials that do not vanish identically. The dimension drop of one then forces minimality over the boundary ideal. Taking relative interior on the child retains the open part, and taking closure retains the whole closed coordinate face. This is the inductive argument needed when the parents satisfy A.1.

### The two central patches

Write the upper two rows of $Y$ as $X$. The central locus $X=0$ is parametrized by the remaining eight entries. The two-row frames in six quotient coordinates have an explicit local section. For a fixed fourth leaf $a$ and a desired frame with columns $D_i$, subtract $a_i w_4$ from each column. Requiring the first two residual pairs to be parallel gives two linear equations for $w_4$. The last pair then determines the third leaf ratio and the fourth opening. In the closed-wall family the fourth ratio varies instead. The compatibility equation has a simple positive root at the second reference frame. Both constructions persist in open neighborhoods of the external data.

One open family shows that the entire central locus lies in the fourth complex component by polynomial continuation. The second family, together with a strict-core degeneration, approaches central points inside the third region. Reflection of the first central coordinate preserves the third complex component and fixes each central point. It reverses the fourth graph bracket at the approximating points and therefore gives an excluded side.

At a noncentral point the quotient constraints give a linear system in a second vector for each projected top row. All cubic minors of that system vanish on the four-wall patch, and the vanishing extends to the complex closure wherever the graph pivots are nonzero. For the chosen quotient graphs the real pencil has strictly negative discriminant. Under this condition the rank equations force each top row to be zero. In that neighborhood the whole real locus is central, lies in the previous boundary and survives A.1 as interior. Eight coordinates separate its points. A chart of dimension twelve would yield a continuous injection from a nonempty open subset of $\mathbb R^{12}$ into $\mathbb R^8$, excluded by the Borsuk–Ulam argument.

The proof requires an open family of positive external matrices. No statement about every positive matrix follows from the two explicit sections. Replacing components by normalizations, changing the interior to the smooth full-dimensional part or changing the residue operator alters the question.
