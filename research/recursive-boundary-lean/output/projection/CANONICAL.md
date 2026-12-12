# A coordinate formulation of the canonical-form axioms

The [full statement](Projection/Answer.lean) is a local candidate for comparison with [Atlas 6](../../input/06-tree-amplituhedron-positive-geometry.md) and [ABL §2.1 and Appendix A](https://arxiv.org/abs/1703.04541v2). The shared Comparator has no official declaration. The [direct real-interior obstruction](Projection/AllSizes.lean) is independent of every convention about orientation and residues below.

## What is quantified

[no_canonical_family](audit/Answer.txt#L343-L358) quantifies over the two normality conventions, then negates the all-size assertion. For each $k\ge1$, $n\ge k+4$, the assertion allows a nonempty real Zariski-open set in the space of all $n\times(k+4)$ matrices. For each matrix in that set with positive ordered maximal minors it asks for an orientation of the whole real interior and a rational top form obeying the recursion for that orientation. The [range formulation](audit/Answer.txt#L359-L375) uses a total map on nonnegative source subspaces. [open_failure](audit/Answer.txt#L318-L336) exhibits an ordinary open family at $(4,10)$ meeting every proposed generic set.

## Real and complex loci

The [real rules](../lean/Boundary/ProjectiveA1.lean) use the usual quotient topology on real projective points. At each step take the boundary in the entire real locus and its homogeneous Zariski closure in complex projective space. On every irreducible component of dimension one less, take the interior of its real intersection with the boundary, then its closure, both relative to that component's whole real locus. Neither operation filters out singular points.

The [real manifold structure](Projection/Oriented.lean) uses a smooth atlas with the given topology. Each parametrization is an immersion in a standard real affine chart. The direction is a Tau Ceti orientation lift, including the sign of the model orientation relative to the standard ordered basis. The [boundary test](Projection/Collar.lean) applies wherever a smooth half-space chart exists. The last coordinate is inward and nonnegative. The first coordinates on the face have the same induced sign as the chart on the positive side. This prescription does not assume a collar at every singular point.

## Differential forms

On the affine section $t_i=1$ the [rational expression](Projection/TopForm.lean) is a finite sum of terms
$$
  (p_I(t)/q(t))\,dt_{I(1)}\wedge\cdots\wedge dt_{I(d)}.
$$
Its coefficient in a local parametrization is computed by the Jacobian determinant of the indicated coordinates. The expression is defined on a dense Zariski open, locally dense on every analytic chart. Equality is tested in all charts on a common dense open and the [quotient](audit/Form.txt#L335-L408) is used for uniqueness. The use of coordinate expressions is motivated by generation of the function field by the affine coordinates and generation of its differential module by their differentials.

The [complex charts](Projection/Coordinate.lean) use ordinary analytic topology and require an injective differential. Each prescribed divisor must have a nonempty dense Zariski open admitting compatible smooth parent and child coordinates. In every such chart with last coordinate $z$, the coefficient of the parent form multiplied by $z$ must extend analytically with nonzero value at the center. At $z=0$ that extension gives the coefficient of the child form in the first coordinates. This fixes the convention with $dz/z$ on the right. The [residue proof](Projection/Residue.lean) checks uniqueness of the central value and nonremovability of this pole. The parent form must extend holomorphically at all smooth points off the specified divisors.

[IsCanonical](Projection/Geometry.lean) fixes an orientation before it tests the unique nonzero form. A single parent expression serves all divisors. Each requires an induced orientation and a canonical child form with the stated residue. The base case is a single point, the entire real locus and the signed value $+1$ or $-1$. [Uniqueness](Projection/Uniqueness.lean) extracts uniqueness for a fixed orientation, the genuine poles on dense opens and the terminal values. Normality, when imposed, is checked on all nonempty standard affine sections by integral closedness of their coordinate domains.

## Review boundary

The coordinate interpretation and its equivalence to external conventions remain for mathematical review. For the initial complex Grassmannian in every size, [the comparison theorem](audit/Field.txt#L378-L406) identifies this quotient bijectively with the top exterior power of Kähler differentials of the graph function field over the complex numbers. It also verifies nonvanishing and sign. The [argument](../../work/FieldForm.md) uses arbitrary ordered pivot charts. The comparison for general singular descendants, agreement with a scheme-theoretic smooth locus and the intrinsic residue map remain open. The real dimension requirement is implemented by a dense manifold interior of the stated dimension in a closed semialgebraic set. A separate general theory of semialgebraic dimension is not assumed or proved here. The [forgetful implication](audit/Answer.txt#L226-L229) is proved internally. The entire negative argument passes through the [weaker atlas-only result](audit/AllSizes.txt#L440-L455). Definitions changing the interior or replacing a component by its normalization require a separate comparison.

## Consistency checks

[Orientation reversal](audit/Reversal.txt#L84-L95) takes the rational form to its negative throughout the recursion, including the uniqueness clause. [Every real projective point](audit/Point.txt#L136-L150) supports both orientations with distinct classes of the two constant forms. This holds with normality imposed. [Analytic pullback](audit/Analytic.txt) proves holomorphicity on the usable domain even when the expression and the parametrization use different pivots. It also verifies the Jacobian formula for a differentiable change of parameters and excludes genuine simple poles from that domain.

## The interval test

[The interval](Projection/Line/Interval.lean) gives an independent positive-dimensional example for the entire recursion. On the complex projective line let $S=\{[x_0:x_1]\mid x_0x_1\ge0\}$ in its real locus, oriented by increasing $t=x_1/x_0$. The [first audit](audit/Line.txt#L206-L264) checks both poles, actual divisors, assigned real parts, global dimension and normality. The [second](audit/Interval.txt#L109-L155) shows that every admissible inward collar induces the prescribed signs and both ends have such a collar. The residues are $+1$ at zero and $-1$ at infinity in every adapted chart.

If $f(t)$ and $g(s)$ are the coefficients of any competing form with $s=1/t$, the Jacobian identity gives $t f(t)=-s g(s)$. Local analytic extensions glue to an entire function of $t$, with limit one at infinity. Liouville's theorem forces it to be one. Thus the [unique form](audit/Interval.txt#L230-L255) is $dt/t$, with its negative for the reversed orientation. Both normality settings work. This tests the definition on a smooth positive example. The [detailed account](../../work/Interval.md) distinguishes this result from the review of singular higher-dimensional conventions.
