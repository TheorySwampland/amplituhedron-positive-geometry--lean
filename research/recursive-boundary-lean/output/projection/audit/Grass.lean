import Projection.Grass.Assertion

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#print Boundary.Projective.increasing
#print Boundary.Projective.alternating
#print Boundary.Projective.pad
#print Boundary.Projective.encode
#print Boundary.Projective.GrMod
#print Boundary.Projective.moduleEquiv
#print Boundary.Projective.relation
#print Boundary.Projective.positivePart
#print Boundary.Projective.push
#print Boundary.Projective.pluckerPoint
#print Boundary.Projective.SourceGrass
#print Boundary.Projective.nonnegative
#print Boundary.Projective.project

#check @Matrix.exists_det_submatrix_eq_sign_mul_plucker
#print axioms Matrix.exists_det_submatrix_eq_sign_mul_plucker
#check @TauCeti.finiteGrassmannian.pluckerMap_frameSpan
#print axioms TauCeti.finiteGrassmannian.pluckerMap_frameSpan
#check @TauCeti.finiteGrassmannian.pluckerMap_injective
#print axioms TauCeti.finiteGrassmannian.pluckerMap_injective
#check @TauCeti.finiteGrassmannian.isOpenQuotientMap_frameSpan
#print axioms TauCeti.finiteGrassmannian.isOpenQuotientMap_frameSpan
#check @TauCeti.finiteGrassmannian.toSubmodule_equivModuleGrassmannian_apply
#print axioms TauCeti.finiteGrassmannian.toSubmodule_equivModuleGrassmannian_apply
#check @Boundary.Projective.increasing_injective
#print axioms Boundary.Projective.increasing_injective
#check @Boundary.Projective.increasing_minor
#print axioms Boundary.Projective.increasing_minor
#check @Boundary.Projective.uniform_sign
#print axioms Boundary.Projective.uniform_sign
#check @Boundary.Projective.coordinate_linear
#print axioms Boundary.Projective.coordinate_linear
#check @Boundary.Projective.alternating_apply
#print axioms Boundary.Projective.alternating_apply
#check @Boundary.Projective.alternating_restrict
#print axioms Boundary.Projective.alternating_restrict
#check @Boundary.Projective.alternating_injective
#print axioms Boundary.Projective.alternating_injective
#check @Boundary.Projective.pad_injective
#print axioms Boundary.Projective.pad_injective
#check @Boundary.Projective.encode_injective
#print axioms Boundary.Projective.encode_injective
#check @Boundary.Projective.nonzero_rows
#print axioms Boundary.Projective.nonzero_rows
#check @Boundary.Projective.encode_rows
#print axioms Boundary.Projective.encode_rows
#check @Boundary.Projective.encode_matrix
#print axioms Boundary.Projective.encode_matrix
#check @Boundary.Projective.mem_range_encode
#print axioms Boundary.Projective.mem_range_encode
#check @Boundary.Projective.moduleEquiv_submodule
#print axioms Boundary.Projective.moduleEquiv_submodule
#check @Boundary.Projective.grass_eq_range
#print axioms Boundary.Projective.grass_eq_range
#check @Boundary.Projective.complexEquiv_apply
#print axioms Boundary.Projective.complexEquiv_apply
#check @Boundary.Projective.encode_continuous
#print axioms Boundary.Projective.encode_continuous
#check @Boundary.Projective.encode_closed
#print axioms Boundary.Projective.encode_closed
#check @Boundary.Projective.rebuild_detList
#print axioms Boundary.Projective.rebuild_detList
#check @Boundary.Projective.rebuilt_minors
#print axioms Boundary.Projective.rebuilt_minors
#check @Boundary.Projective.relation_homogeneous
#print axioms Boundary.Projective.relation_homogeneous
#check @Boundary.Projective.map_relation
#print axioms Boundary.Projective.map_relation
#check @Boundary.Projective.eval_relation
#print axioms Boundary.Projective.eval_relation
#check @Boundary.Projective.relation_vanishes
#print axioms Boundary.Projective.relation_vanishes
#check @Boundary.Projective.range_iff_equations
#print axioms Boundary.Projective.range_iff_equations
#check @Boundary.Projective.grass_equations
#print axioms Boundary.Projective.grass_equations
#check @Boundary.Projective.grass_defined
#print axioms Boundary.Projective.grass_defined
#check @Boundary.Projective.real_grass_eq
#print axioms Boundary.Projective.real_grass_eq
#check @Boundary.Projective.realHomeomorph_apply
#print axioms Boundary.Projective.realHomeomorph_apply
#check @Boundary.Projective.realEquiv_apply
#print axioms Boundary.Projective.realEquiv_apply
#check @Boundary.Projective.subspace_le
#print axioms Boundary.Projective.subspace_le
#check @Boundary.Projective.subspace_mul
#print axioms Boundary.Projective.subspace_mul
#check @Boundary.Projective.flipFirst_det
#print axioms Boundary.Projective.flipFirst_det
#check @Boundary.Projective.representative_sign
#print axioms Boundary.Projective.representative_sign
#check @Boundary.Projective.frame_closed
#print axioms Boundary.Projective.frame_closed
#check @Boundary.Projective.positivePart_closed
#print axioms Boundary.Projective.positivePart_closed
#check @Boundary.Projective.positivePart_compact
#print axioms Boundary.Projective.positivePart_compact
#check @Boundary.Projective.push_submodule
#print axioms Boundary.Projective.push_submodule
#check @Boundary.Projective.push_span
#print axioms Boundary.Projective.push_span
#check @Boundary.Projective.push_nonzero
#print axioms Boundary.Projective.push_nonzero
#check @Boundary.Projective.push_frame
#print axioms Boundary.Projective.push_frame
#check @Boundary.Projective.encode_push
#print axioms Boundary.Projective.encode_push
#check @Boundary.Projective.push_continuous
#print axioms Boundary.Projective.push_continuous
#check @Boundary.Projective.image_range
#print axioms Boundary.Projective.image_range
#check @Boundary.Projective.tree_compact
#print axioms Boundary.Projective.tree_compact
#check @Boundary.Projective.tree_closed
#print axioms Boundary.Projective.tree_closed
#check @Boundary.Projective.range_properties
#print axioms Boundary.Projective.range_properties
#check @Boundary.Projective.pluckerPoint_injective
#print axioms Boundary.Projective.pluckerPoint_injective
#check @Boundary.Projective.complex_grass
#print axioms Boundary.Projective.complex_grass
#check @Boundary.Projective.real_grass
#print axioms Boundary.Projective.real_grass
#check @Boundary.Projective.project_submodule
#print axioms Boundary.Projective.project_submodule
#check @Boundary.Projective.project_rows
#print axioms Boundary.Projective.project_rows
#check @Boundary.Projective.projected_set
#print axioms Boundary.Projective.projected_set
#check @Boundary.Projective.no_grassmannian_atlases
#print axioms Boundary.Projective.no_grassmannian_atlases
#check @Boundary.Projective.no_grassmannian_family
#print axioms Boundary.Projective.no_grassmannian_family
