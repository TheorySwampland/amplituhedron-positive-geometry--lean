import Projection.Minimal

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.Positive
#print Boundary.RealZariskiOpen
#print Boundary.EverySize
#print Boundary.ABL.tree
#print Boundary.ABL.inside
#print Boundary.ABL.boundarySet
#print Boundary.ABL.algebraicSet
#print Boundary.ABL.boundaryPiece
#print Boundary.ABL.child
#print Boundary.ABL.ChartTrace
#print Boundary.ABL.Step
#print Boundary.ABL.Patch
#print Boundary.ABL.Obstruction
#print Boundary.ABL.FourCuts
#print Boundary.ABL.HasFlag
#print Boundary.ABL.ManifoldAtFour

#check @Boundary.Pivot.Plucker.Restriction.lift_component
#print axioms Boundary.Pivot.Plucker.Restriction.lift_component
#check @Boundary.ABL.ChartTrace.points
#print axioms Boundary.ABL.ChartTrace.points
#check @Boundary.ABL.ChartTrace.interior
#print axioms Boundary.ABL.ChartTrace.interior
#check @Boundary.ABL.ChartTrace.boundary
#print axioms Boundary.ABL.ChartTrace.boundary
#check @Boundary.ABL.ChartTrace.descend
#print axioms Boundary.ABL.ChartTrace.descend
#check @Boundary.ABL.init_trace
#print axioms Boundary.ABL.init_trace
#check @Boundary.ABL.Patch.of_chart
#print axioms Boundary.ABL.Patch.of_chart
#check @Boundary.ABL.Step.propagate
#print axioms Boundary.ABL.Step.propagate
#check @Boundary.ABL.FourCuts.fails
#print axioms Boundary.ABL.FourCuts.fails
#check @Boundary.ABL.regularize_dense
#print axioms Boundary.ABL.regularize_dense
#check @Boundary.ABL.boundary_approaches
#print axioms Boundary.ABL.boundary_approaches
#check @Boundary.ABL.obstruction_of_charts
#print axioms Boundary.ABL.obstruction_of_charts
#check @Boundary.ABL.path_of_selection
#print axioms Boundary.ABL.path_of_selection
#check @Boundary.ABL.flag_of_selection
#print axioms Boundary.ABL.flag_of_selection
#check @Boundary.ABL.positive_flag
#print axioms Boundary.ABL.positive_flag
#check @Boundary.ABL.four_of_data
#print axioms Boundary.ABL.four_of_data
#check @Boundary.ABL.four_near
#print axioms Boundary.ABL.four_near
#check @Boundary.ABL.four_open_family
#print axioms Boundary.ABL.four_open_family
#check @Boundary.ABL.four_in_every_open
#print axioms Boundary.ABL.four_in_every_open
#check @Boundary.ABL.Recursive.manifold_at_four
#print axioms Boundary.ABL.Recursive.manifold_at_four
#check @Boundary.ABL.FourCuts.not_manifold
#print axioms Boundary.ABL.FourCuts.not_manifold
#check @Boundary.ABL.no_open_at_four
#print axioms Boundary.ABL.no_open_at_four
#check @Boundary.ABL.transfer_at_four
#print axioms Boundary.ABL.transfer_at_four
