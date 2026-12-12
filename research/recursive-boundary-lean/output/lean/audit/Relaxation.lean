import Boundary.Relaxation

/-! Comparison with a single change to A.1 at the fourth cut. -/

set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

#print Boundary.Affine.ri
#print Boundary.Affine.induced
#print Boundary.FourStep.S₃
#print Boundary.FourStep.S₄
#print Boundary.Pivot.fourthInterior
#print Boundary.Pivot.chartPoints
#print Boundary.Pivot.chartClosure
#print Boundary.Pivot.fourthFiltered
#print Boundary.Pivot.FilterDifference

#check @Boundary.Pivot.chartPoints_subset
#print axioms Boundary.Pivot.chartPoints_subset
#check @Boundary.Pivot.chartPoints_nonempty
#print axioms Boundary.Pivot.chartPoints_nonempty
#check @Boundary.Pivot.closed_real_boundary
#print axioms Boundary.Pivot.closed_real_boundary
#check @Boundary.Pivot.chartClosure_nonempty
#print axioms Boundary.Pivot.chartClosure_nonempty
#check @Boundary.Pivot.outside_chart_closure
#print axioms Boundary.Pivot.outside_chart_closure
#check @Boundary.Pivot.chartClosure_ssubset
#print axioms Boundary.Pivot.chartClosure_ssubset
#check @Boundary.Pivot.filter_difference
#print axioms Boundary.Pivot.filter_difference
#check @Boundary.Pivot.open_filter_difference
#print axioms Boundary.Pivot.open_filter_difference
