import Boundary.Interior

/-! Source smoothing, real chart cover and density. -/
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.SourceFrame
#print Boundary.StrictFrame
#print Matrix.gaussianSmoothing
#print Boundary.Pivot.FullFrame
#print Boundary.Pivot.Plane
#print Boundary.Pivot.amplituhedron

#check @PaperLib.Real.sum_zeroMultiplicity_expPoly_le_card_sub_one
#print axioms PaperLib.Real.sum_zeroMultiplicity_expPoly_le_card_sub_one
#check @PaperLib.Real.det_exp_mul_pos
#print axioms PaperLib.Real.det_exp_mul_pos
#check @Matrix.gaussianSmoothing_minor_pos
#print axioms Matrix.gaussianSmoothing_minor_pos
#check @Matrix.tendsto_gaussianSmoothing_atTop
#print axioms Matrix.tendsto_gaussianSmoothing_atTop
#check @Boundary.strictFrame_open
#print axioms Boundary.strictFrame_open
#check @Boundary.StrictFrame.source
#print axioms Boundary.StrictFrame.source
#check @Boundary.SourceFrame.smooth
#print axioms Boundary.SourceFrame.smooth
#check @Boundary.tendsto_smooth
#print axioms Boundary.tendsto_smooth
#check @Boundary.strict_dense
#print axioms Boundary.strict_dense
#check @Boundary.Pivot.graph_through
#print axioms Boundary.Pivot.graph_through
#check @Boundary.Pivot.plane_chart
#print axioms Boundary.Pivot.plane_chart
#check @Boundary.Pivot.plane_atlas
#print axioms Boundary.Pivot.plane_atlas
#check @Boundary.Pivot.ambient_atlas
#print axioms Boundary.Pivot.ambient_atlas
#check @Boundary.Pivot.open_atlas
#print axioms Boundary.Pivot.open_atlas
#check @Boundary.Pivot.external_retraction
#print axioms Boundary.Pivot.external_retraction
#check @Boundary.Pivot.continuous_targetFrame
#print axioms Boundary.Pivot.continuous_targetFrame
#check @Boundary.Pivot.strict_interior
#print axioms Boundary.Pivot.strict_interior
#check @Boundary.Pivot.image_subset_closure_interior
#print axioms Boundary.Pivot.image_subset_closure_interior
