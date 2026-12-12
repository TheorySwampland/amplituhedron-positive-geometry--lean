import Boundary.ActualTrace
import Boundary.Selection
import Boundary.Grassmannian

/-! The intrinsic four traces and the separate requirement for selecting components. -/
attribute [local irreducible] Boundary.Positive Matrix.det
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

#print Boundary.FourStep.Traces
#print Boundary.FourStep.Selected
#print Boundary.Pivot.fourthInterior
#print Boundary.Pivot.HasPatch
#print Boundary.Pivot.TwoPatches

#check @Boundary.Pivot.planeEquivGrassmannian
#print axioms Boundary.Pivot.planeEquivGrassmannian
#check @Boundary.Pivot.planeEquivGrassmannian_toSubmodule
#print axioms Boundary.Pivot.planeEquivGrassmannian_toSubmodule
#check @Boundary.Orthant.with_closure
#print axioms Boundary.Orthant.with_closure
#check @Boundary.FourStep.real_traces
#print axioms Boundary.FourStep.real_traces
#check @Boundary.FourStep.select_four
#print axioms Boundary.FourStep.select_four
#check @Boundary.FourStep.exists_twelve_patch
#print axioms Boundary.FourStep.exists_twelve_patch
#check @Boundary.Pivot.bracket_nonneg_of_mem_closure
#print axioms Boundary.Pivot.bracket_nonneg_of_mem_closure
#check @Boundary.Pivot.reflect_outside_closure
#print axioms Boundary.Pivot.reflect_outside_closure
#check @Boundary.Pivot.third_trace_subset
#print axioms Boundary.Pivot.third_trace_subset
#check @Boundary.Pivot.trace_boundary
#print axioms Boundary.Pivot.trace_boundary
#check @Boundary.Pivot.boundary_of_trace
#print axioms Boundary.Pivot.boundary_of_trace
#check @Boundary.Pivot.two_patches
#print axioms Boundary.Pivot.two_patches
#check @Boundary.Pivot.open_two_patches
#print axioms Boundary.Pivot.open_two_patches
