import Projection.Form.Bijection

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.Canonical.FieldForm.R
#print Boundary.Canonical.FieldForm.K
#print Boundary.Canonical.FieldForm.Differential
#print Boundary.Canonical.FieldForm.Top
#print Boundary.Canonical.FieldForm.embed
#print Boundary.Canonical.FieldForm.basis
#print Boundary.Canonical.FieldForm.derive
#print Boundary.Canonical.FieldForm.coefficient
#print Boundary.Canonical.FieldForm.volume
#print Boundary.Canonical.FieldForm.Space
#print Boundary.Canonical.FieldForm.Rep
#print Boundary.Canonical.FieldForm.order
#print Boundary.Canonical.FieldForm.ordered
#print Boundary.Canonical.FieldForm.minor
#print Boundary.Canonical.FieldForm.graph
#print Boundary.Canonical.FieldForm.ratio
#print Boundary.Canonical.FieldForm.scalar
#print Boundary.Canonical.FieldForm.symbol
#print Boundary.Canonical.FieldForm.fraction
#print Boundary.Canonical.FieldForm.interpret
#print Boundary.Canonical.FieldForm.comparison

#check @KaehlerDifferential.mvPolynomialBasis_repr_apply
#print axioms KaehlerDifferential.mvPolynomialBasis_repr_apply
#check @KaehlerDifferential.isLocalizedModule_map
#print axioms KaehlerDifferential.isLocalizedModule_map
#check @Module.Basis.ofIsLocalizedModule_repr_apply
#print axioms Module.Basis.ofIsLocalizedModule_repr_apply
#check @exteriorPower.basis_coord
#print axioms exteriorPower.basis_coord
#check @exteriorPower.ιMultiDual_apply_ιMulti
#print axioms exteriorPower.ιMultiDual_apply_ιMulti
#check @IsFractionRing.div_surjective
#print axioms IsFractionRing.div_surjective
#check @Boundary.Canonical.FieldForm.basis_apply
#print axioms Boundary.Canonical.FieldForm.basis_apply
#check @Boundary.Canonical.FieldForm.derive_embed
#print axioms Boundary.Canonical.FieldForm.derive_embed
#check @Boundary.Canonical.FieldForm.coefficient_derivatives
#print axioms Boundary.Canonical.FieldForm.coefficient_derivatives
#check @Boundary.Canonical.FieldForm.coefficient_injective
#print axioms Boundary.Canonical.FieldForm.coefficient_injective
#check @Boundary.Canonical.FieldForm.coefficient_volume
#print axioms Boundary.Canonical.FieldForm.coefficient_volume
#check @Boundary.Canonical.FieldForm.coefficientEquiv
#print axioms Boundary.Canonical.FieldForm.coefficientEquiv
#check @Boundary.Canonical.FieldForm.Rep.same_value
#print axioms Boundary.Canonical.FieldForm.Rep.same_value
#check @Boundary.Canonical.FieldForm.Rep.unique
#print axioms Boundary.Canonical.FieldForm.Rep.unique
#check @Boundary.Canonical.FieldForm.eval_partial
#print axioms Boundary.Canonical.FieldForm.eval_partial
#check @Boundary.Canonical.FieldForm.Rep.polynomial
#print axioms Boundary.Canonical.FieldForm.Rep.polynomial
#check @Boundary.Canonical.FieldForm.Rep.differentiate
#print axioms Boundary.Canonical.FieldForm.Rep.differentiate
#check @Boundary.Canonical.FieldForm.Rep.jacobian
#print axioms Boundary.Canonical.FieldForm.Rep.jacobian
#check @Boundary.Canonical.FieldForm.coordinates
#print axioms Boundary.Canonical.FieldForm.coordinates
#check @Boundary.Canonical.FieldForm.graph_range
#print axioms Boundary.Canonical.FieldForm.graph_range
#check @Boundary.Canonical.FieldForm.graph_cover
#print axioms Boundary.Canonical.FieldForm.graph_cover
#check @Boundary.Canonical.FieldForm.eval_minor
#print axioms Boundary.Canonical.FieldForm.eval_minor
#check @Boundary.Canonical.FieldForm.minor_one
#print axioms Boundary.Canonical.FieldForm.minor_one
#check @Boundary.Canonical.FieldForm.minor_ordered
#print axioms Boundary.Canonical.FieldForm.minor_ordered
#check @Boundary.Canonical.FieldForm.analytic_embedding
#print axioms Boundary.Canonical.FieldForm.analytic_embedding
#check @Boundary.Canonical.FieldForm.graphChart
#print axioms Boundary.Canonical.FieldForm.graphChart
#check @Boundary.Canonical.FieldForm.smooth_iff
#print axioms Boundary.Canonical.FieldForm.smooth_iff
#check @Boundary.Canonical.FieldForm.zariski_analytic
#print axioms Boundary.Canonical.FieldForm.zariski_analytic
#check @Boundary.Canonical.FieldForm.domain_open
#print axioms Boundary.Canonical.FieldForm.domain_open
#check @Boundary.Canonical.FieldForm.graph_generates
#print axioms Boundary.Canonical.FieldForm.graph_generates
#check @Boundary.Canonical.FieldForm.frequent
#print axioms Boundary.Canonical.FieldForm.frequent
#check @Boundary.Canonical.FieldForm.rational_iff
#print axioms Boundary.Canonical.FieldForm.rational_iff
#check @Boundary.Canonical.FieldForm.pivot_ne
#print axioms Boundary.Canonical.FieldForm.pivot_ne
#check @Boundary.Canonical.FieldForm.denominator_ne
#print axioms Boundary.Canonical.FieldForm.denominator_ne
#check @Boundary.Canonical.FieldForm.pull_rep
#print axioms Boundary.Canonical.FieldForm.pull_rep
#check @Boundary.Canonical.FieldForm.change
#print axioms Boundary.Canonical.FieldForm.change
#check @Boundary.Canonical.FieldForm.symbol_eq
#print axioms Boundary.Canonical.FieldForm.symbol_eq
#check @Boundary.Canonical.FieldForm.same_iff
#print axioms Boundary.Canonical.FieldForm.same_iff
#check @Boundary.Canonical.FieldForm.nonzero_iff
#print axioms Boundary.Canonical.FieldForm.nonzero_iff
#check @Boundary.Canonical.FieldForm.fraction_valid
#print axioms Boundary.Canonical.FieldForm.fraction_valid
#check @Boundary.Canonical.FieldForm.fraction_pull
#print axioms Boundary.Canonical.FieldForm.fraction_pull
#check @Boundary.Canonical.FieldForm.fraction_coefficient
#print axioms Boundary.Canonical.FieldForm.fraction_coefficient
#check @Boundary.Canonical.FieldForm.interpret_injective
#print axioms Boundary.Canonical.FieldForm.interpret_injective
#check @Boundary.Canonical.FieldForm.interpret_surjective
#print axioms Boundary.Canonical.FieldForm.interpret_surjective
#check @Boundary.Canonical.FieldForm.compare_form
#print axioms Boundary.Canonical.FieldForm.compare_form
#check @Boundary.Canonical.FieldForm.compare_nonzero
#print axioms Boundary.Canonical.FieldForm.compare_nonzero
#check @Boundary.Canonical.FieldForm.compare_opposite
#print axioms Boundary.Canonical.FieldForm.compare_opposite
#check @Boundary.Canonical.FieldForm.canonical_nonzero
#print axioms Boundary.Canonical.FieldForm.canonical_nonzero
