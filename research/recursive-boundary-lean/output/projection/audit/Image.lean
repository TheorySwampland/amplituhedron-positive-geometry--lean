import Projection.Image

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

theorem Audit.projections : TauCeti.HasSemialgebraicProjections ℝ := inferInstance

#print TauCeti.HasSemialgebraicProjections
#print TauCeti.IsSemialgebraic
#print Boundary.Affine.FiniteSigns
#print Boundary.Pivot.region
#print Boundary.Pivot.Projection.formula
#print Boundary.Affine.Component
#print Boundary.FourStep.Selected

#check @Audit.projections
#print axioms Audit.projections
#check @TauCeti.exists_isCAD_signInvariant
#print axioms TauCeti.exists_isCAD_signInvariant
#check @TauCeti.IsSemialgebraic.setOf_exists_sumElim
#print axioms TauCeti.IsSemialgebraic.setOf_exists_sumElim
#check @TauCeti.IsSemialgebraic.closure
#print axioms TauCeti.IsSemialgebraic.closure
#check @TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval
#print axioms TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval
#check @Boundary.Affine.finiteSigns_of_semialgebraic
#print axioms Boundary.Affine.finiteSigns_of_semialgebraic
#check @Boundary.Affine.semialgebraic_zero
#print axioms Boundary.Affine.semialgebraic_zero
#check @Boundary.Affine.semialgebraic_complex_zero
#print axioms Boundary.Affine.semialgebraic_complex_zero
#check @Boundary.Affine.semialgebraic_realLocus
#print axioms Boundary.Affine.semialgebraic_realLocus
#check @Boundary.Affine.ri_as_difference
#print axioms Boundary.Affine.ri_as_difference
#check @Boundary.Affine.semialgebraic_ri
#print axioms Boundary.Affine.semialgebraic_ri
#check @Boundary.Affine.semialgebraic_induced
#print axioms Boundary.Affine.semialgebraic_induced
#check @Boundary.Affine.selected_of_semialgebraic
#print axioms Boundary.Affine.selected_of_semialgebraic
#check @Boundary.Pivot.Projection.formula_semialgebraic
#print axioms Boundary.Pivot.Projection.formula_semialgebraic
#check @Boundary.Pivot.Projection.eval_pivot_det
#print axioms Boundary.Pivot.Projection.eval_pivot_det
#check @Boundary.Pivot.Projection.formula_iff
#print axioms Boundary.Pivot.Projection.formula_iff
#check @Boundary.Pivot.Projection.region_projection
#print axioms Boundary.Pivot.Projection.region_projection
#check @Boundary.Pivot.Projection.actual_image
#print axioms Boundary.Pivot.Projection.actual_image
#check @Boundary.Pivot.Projection.actual_four
#print axioms Boundary.Pivot.Projection.actual_four
