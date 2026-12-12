import Boundary.Main

/-! Read the exported types independently of the proof scripts. -/

attribute [local irreducible] Boundary.Positive Matrix.det
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

#print Boundary.Positive
#print Boundary.Nonnegative
#print Boundary.SourceFrame
#print Boundary.RealZariskiOpen
#print Boundary.GenericPositive
#print Boundary.EverySize
#print Boundary.graphFrameIn
#print Boundary.spanRows
#print Boundary.chartImage
#print Boundary.Affine.dim
#print Boundary.Affine.equations
#print Boundary.Affine.realLocus
#print Boundary.Affine.ri
#print Boundary.Affine.boundary
#print Boundary.Affine.induced
#print Boundary.Affine.Component
#print Boundary.Affine.FiniteSigns
#print Boundary.Affine.RegularRegion
#print Boundary.Affine.Required
#print Boundary.Necessary
#print Boundary.GenericRecursion

#check @Boundary.GenericRecursion.of_everySize
#print axioms Boundary.GenericRecursion.of_everySize
#check @Boundary.Window.dim_exact
#print axioms Boundary.Window.dim_exact
#check @Boundary.FourStep.descend_four
#print axioms Boundary.FourStep.descend_four
#check @Boundary.Pivot.physical_orthant
#print axioms Boundary.Pivot.physical_orthant
#check @Boundary.Pivot.rank_equations_near
#print axioms Boundary.Pivot.rank_equations_near
#check @Boundary.Pivot.true_boundary_near
#print axioms Boundary.Pivot.true_boundary_near
#check @Boundary.Pivot.fourth_defect
#print axioms Boundary.Pivot.fourth_defect
#check @Boundary.Pivot.recursion_fails
#print axioms Boundary.Pivot.recursion_fails
#check @Boundary.chartImage_1278
#print axioms Boundary.chartImage_1278
#check @Boundary.necessary_in_chart
#print axioms Boundary.necessary_in_chart
#check @Boundary.eventually_bothData
#print axioms Boundary.eventually_bothData
#check @Boundary.eventually_not_necessary
#print axioms Boundary.eventually_not_necessary
#check @Boundary.open_counterexample
#print axioms Boundary.open_counterexample
#check @Boundary.counterexample_in_every_open
#print axioms Boundary.counterexample_in_every_open
#check @Boundary.fixed_failure
#print axioms Boundary.fixed_failure
#check @Boundary.generic_failure
#print axioms Boundary.generic_failure
#check @Boundary.transfer
#print axioms Boundary.transfer
