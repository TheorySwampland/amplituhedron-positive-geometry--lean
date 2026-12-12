import Projection.Continuous

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

theorem Audit.hausdorff : T2Space (TauCeti.finiteGrassmannian ℝ 4 8) := inferInstance
theorem Audit.compact : CompactSpace (TauCeti.finiteGrassmannian ℝ 4 10) := inferInstance

#print TauCeti.finiteGrassmannian
#print TauCeti.finiteFullRankFrame
#print Boundary.Pivot.Plane
#print Boundary.Pivot.sourcePart
#print Boundary.Pivot.sourceMap
#print Boundary.Pivot.RepresentingRows
#print Boundary.Pivot.forgetRows

#check @Audit.hausdorff
#print axioms Audit.hausdorff
#check @Audit.compact
#print axioms Audit.compact
#check @TauCeti.finiteGrassmannian.isQuotientMap_frameSpan
#print axioms TauCeti.finiteGrassmannian.isQuotientMap_frameSpan
#check @TauCeti.finiteGrassmannian.isOpenQuotientMap_frameSpan
#print axioms TauCeti.finiteGrassmannian.isOpenQuotientMap_frameSpan
#check @TauCeti.finiteGrassmannian.continuous_pluckerMap
#print axioms TauCeti.finiteGrassmannian.continuous_pluckerMap
#check @TauCeti.finiteGrassmannian.pluckerMap_injective
#print axioms TauCeti.finiteGrassmannian.pluckerMap_injective
#check @Boundary.Pivot.reverseRows_span
#print axioms Boundary.Pivot.reverseRows_span
#check @Boundary.Pivot.reverseRows_det
#print axioms Boundary.Pivot.reverseRows_det
#check @Boundary.Pivot.nonnegative_representative
#print axioms Boundary.Pivot.nonnegative_representative
#check @Boundary.Pivot.nonnegative_closed
#print axioms Boundary.Pivot.nonnegative_closed
#check @Boundary.Pivot.representative_closed
#print axioms Boundary.Pivot.representative_closed
#check @Boundary.Pivot.realGrassHomeomorph
#print axioms Boundary.Pivot.realGrassHomeomorph
#check @Boundary.Pivot.realGrass_submodule
#print axioms Boundary.Pivot.realGrass_submodule
#check @Boundary.Pivot.planeHausdorff
#print axioms Boundary.Pivot.planeHausdorff
#check @Boundary.Pivot.planeCompact
#print axioms Boundary.Pivot.planeCompact
#check @Boundary.Pivot.sourcePart_closed
#print axioms Boundary.Pivot.sourcePart_closed
#check @Boundary.Pivot.sourcePart_compact
#print axioms Boundary.Pivot.sourcePart_compact
#check @Boundary.Pivot.sourceEquiv
#print axioms Boundary.Pivot.sourceEquiv
#check @Boundary.Pivot.quotient_forgetRows
#print axioms Boundary.Pivot.quotient_forgetRows
#check @Boundary.Pivot.sourceMap_frame
#print axioms Boundary.Pivot.sourceMap_frame
#check @Boundary.Pivot.sourceMap_continuous
#print axioms Boundary.Pivot.sourceMap_continuous
#check @Boundary.Pivot.sourceMap_range
#print axioms Boundary.Pivot.sourceMap_range
#check @Boundary.Pivot.tree_compact
#print axioms Boundary.Pivot.tree_compact
#check @Boundary.Pivot.tree_closed
#print axioms Boundary.Pivot.tree_closed
#check @Boundary.Pivot.chart_closed
#print axioms Boundary.Pivot.chart_closed
