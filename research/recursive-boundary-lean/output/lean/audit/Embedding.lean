import Boundary.ProjectiveEmbedding

/-! The complex carrier, its image as a projective zero set and its topology. -/

set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

#print Boundary.Pivot.Plucker.delta
#print Boundary.Pivot.Plucker.reconstruct
#print Boundary.Pivot.Plucker.quartic
#print Boundary.Pivot.Plucker.framePoint
#print Boundary.Pivot.Plucker.spanRowsC
#print Boundary.Pivot.Plucker.FourSpace
#print Boundary.Pivot.Plucker.ProjectivePoint.repFrame
#print Boundary.Pivot.Plucker.ProjectivePoint.fourSpace
#print Boundary.Pivot.Plucker.Lines
#print Boundary.Pivot.Plucker.principal
#print Boundary.Pivot.Plucker.zariskiLines
#print Boundary.Pivot.Plucker.ProjectivePoint.line

#check @Boundary.Pivot.Plucker.reconstruct_delta
#print axioms Boundary.Pivot.Plucker.reconstruct_delta
#check @Boundary.Pivot.Plucker.reconstructed_minors
#print axioms Boundary.Pivot.Plucker.reconstructed_minors
#check @Boundary.Pivot.Plucker.quartic_homogeneous
#print axioms Boundary.Pivot.Plucker.quartic_homogeneous
#check @Boundary.Pivot.Plucker.map_quartic
#print axioms Boundary.Pivot.Plucker.map_quartic
#check @Boundary.Pivot.Plucker.eval_quartic
#print axioms Boundary.Pivot.Plucker.eval_quartic
#check @Boundary.Pivot.Plucker.quartic_vanishes
#print axioms Boundary.Pivot.Plucker.quartic_vanishes
#check @Boundary.Pivot.Plucker.framePoint_eq_iff
#print axioms Boundary.Pivot.Plucker.framePoint_eq_iff
#check @Boundary.Pivot.Plucker.frame_image_iff
#print axioms Boundary.Pivot.Plucker.frame_image_iff
#check @Boundary.Pivot.Plucker.full_iff_finrankC
#print axioms Boundary.Pivot.Plucker.full_iff_finrankC
#check @Boundary.Pivot.Plucker.spanRowsC_le_iff
#print axioms Boundary.Pivot.Plucker.spanRowsC_le_iff
#check @Boundary.Pivot.Plucker.spanRowsC_iff_conditions
#print axioms Boundary.Pivot.Plucker.spanRowsC_iff_conditions
#check @Boundary.Pivot.Plucker.fourSpaceEquiv
#print axioms Boundary.Pivot.Plucker.fourSpaceEquiv
#check @Boundary.Pivot.Plucker.ProjectivePoint.fourSpace_eq
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.fourSpace_eq
#check @Boundary.Pivot.Plucker.ProjectivePoint.fourSpace_injective
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.fourSpace_injective
#check @Boundary.Pivot.Plucker.ProjectivePoint.fourSpace_surjective
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.fourSpace_surjective
#check @Boundary.Pivot.Plucker.ProjectivePoint.complexGrassmannian
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.complexGrassmannian
#check @Boundary.Pivot.Plucker.ProjectivePoint.complexGrassmannian_span
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.complexGrassmannian_span
#check @Boundary.Pivot.Plucker.framePoint_eval_zero
#print axioms Boundary.Pivot.Plucker.framePoint_eval_zero
#check @Boundary.Pivot.Plucker.ProjectivePoint.line_injective
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.line_injective
#check @Boundary.Pivot.Plucker.ProjectivePoint.line_inducing
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.line_inducing
#check @Boundary.Pivot.Plucker.ProjectivePoint.mem_line_range
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.mem_line_range
#check @Boundary.Pivot.Plucker.ProjectivePoint.line_closedEmbedding
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.line_closedEmbedding
#check @Boundary.Pivot.Plucker.ProjectivePoint.grass_line_range
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.grass_line_range
