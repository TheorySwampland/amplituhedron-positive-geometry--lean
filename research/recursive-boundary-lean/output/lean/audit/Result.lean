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

#print Boundary.sample
#print Boundary.normalized
#print Boundary.positions1278
#print Boundary.Pivot.region
#print Boundary.Pivot.window
#print Boundary.Pivot.DataChart
#print Boundary.Pivot.dataChart
#print Boundary.Pivot.normalizedChart
#print Boundary.Pivot.physicalWindow
#print Boundary.FourStep.first
#print Boundary.FourStep.second
#print Boundary.FourStep.third
#print Boundary.FourStep.walls
#print Boundary.FourStep.S₁
#print Boundary.FourStep.S₂
#print Boundary.FourStep.S₃
#print Boundary.FourStep.S₄
#print Boundary.Reach.thirdChart
#print Boundary.Reach.fourthChart
#print Boundary.FourLeafRows
#print Boundary.rowEquations
#print Boundary.central
#print Boundary.referencePoint

#check @Boundary.rank_iff_ordered_minor
#print axioms Boundary.rank_iff_ordered_minor
#check @Boundary.sourceFrame_iff_finrank
#print axioms Boundary.sourceFrame_iff_finrank
#check @Boundary.chartImage_iff_finrank
#print axioms Boundary.chartImage_iff_finrank
#check @Boundary.GenericRecursion.of_everySize
#print axioms Boundary.GenericRecursion.of_everySize
#check @Boundary.Window.dim_exact
#print axioms Boundary.Window.dim_exact
#check @Boundary.FourStep.descend_four
#print axioms Boundary.FourStep.descend_four
#check @Boundary.Pivot.Family.rat_forward
#print axioms Boundary.Pivot.Family.rat_forward
#check @Boundary.Pivot.Family.rat_inverse
#print axioms Boundary.Pivot.Family.rat_inverse
#check @Boundary.Pivot.Family.coordEquiv
#print axioms Boundary.Pivot.Family.coordEquiv
#check @Boundary.Pivot.Family.bichart
#print axioms Boundary.Pivot.Family.bichart
#check @Boundary.bracket_openSource_factor
#print axioms Boundary.bracket_openSource_factor
#check @Boundary.bracket_openSource_coeff_pos
#print axioms Boundary.bracket_openSource_coeff_pos
#check @Boundary.opening_nonneg_of_source
#print axioms Boundary.opening_nonneg_of_source
#check @Boundary.openSource_image_iff
#print axioms Boundary.openSource_image_iff
#check @Boundary.Pivot.rowSource_physical_iff
#print axioms Boundary.Pivot.rowSource_physical_iff
#check @Boundary.Pivot.rowSource_image_iff
#print axioms Boundary.Pivot.rowSource_image_iff
#check @Boundary.Pivot.actual_orthant
#print axioms Boundary.Pivot.actual_orthant
#check @Boundary.Pivot.third_region
#print axioms Boundary.Pivot.third_region
#check @Boundary.Pivot.fourth_patch
#print axioms Boundary.Pivot.fourth_patch
#check @Boundary.Pivot.reflect_third
#print axioms Boundary.Pivot.reflect_third
#check @Boundary.Pivot.boundary_of_third
#print axioms Boundary.Pivot.boundary_of_third
#check @Boundary.Reach.LeadingBasis.exists_strict_path
#print axioms Boundary.Reach.LeadingBasis.exists_strict_path
#check @Boundary.Reach.centerFrame_mem_closure
#print axioms Boundary.Reach.centerFrame_mem_closure
#check @Boundary.Reach.centerFrame_mem_closed_closure
#print axioms Boundary.Reach.centerFrame_mem_closed_closure
#check @Boundary.OpenData.mem_thirdChart_closure
#print axioms Boundary.OpenData.mem_thirdChart_closure
#check @Boundary.ClosedData.mem_fourthChart_closure
#print axioms Boundary.ClosedData.mem_fourthChart_closure
#check @Boundary.Transversal.Common.rank
#print axioms Boundary.Transversal.Common.rank
#check @Boundary.FourLeafRows.common
#print axioms Boundary.FourLeafRows.common
#check @Boundary.FourLeafRows.equations
#print axioms Boundary.FourLeafRows.equations
#check @Boundary.transfer_nonzero_chart
#print axioms Boundary.transfer_nonzero_chart
#check @Boundary.eventually_rowEquations_of_fourLeafRows
#print axioms Boundary.eventually_rowEquations_of_fourLeafRows
#check @Boundary.Pivot.fourLeafRows_normalized_sparse
#print axioms Boundary.Pivot.fourLeafRows_normalized_sparse
#check @Boundary.fourth_patch_of_two_graphs
#print axioms Boundary.fourth_patch_of_two_graphs
#check @Boundary.Pivot.closed_graph_mem
#print axioms Boundary.Pivot.closed_graph_mem
#check @Boundary.Pivot.third_inclusion
#print axioms Boundary.Pivot.third_inclusion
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
