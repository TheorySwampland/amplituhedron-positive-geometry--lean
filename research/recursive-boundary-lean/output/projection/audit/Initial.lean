import Projection.Grass.Initial

set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

namespace Audit
open Boundary.Projective

theorem grass_dimension (k : ℕ) :
    @topologicalKrullDim (grass k)
      (TopologicalSpace.induced (Subtype.val : grass k → _) (zariski (Labels k))) = 4 * (k : WithBot ℕ∞) :=
  Chart.grass_dimension k

theorem affine_dimension (ι : Type) [Finite ι] :
    @topologicalKrullDim (ι → ℂ) (AffineSpace.topology ι) = Nat.card ι := AffineSpace.dimension _

theorem initial_krull (k : ℕ) :
    @IsIrreducible _ (zariski (Labels k)) (grass k) := grass_irreducible k

end Audit

#print Boundary.Projective.Chart.pivot
#print Boundary.Projective.Chart.free
#print Boundary.Projective.Chart.entry
#print Boundary.Projective.Chart.frame
#print Boundary.Projective.Chart.param
#print Boundary.Projective.Chart.chart
#print Boundary.Projective.Chart.restrict
#print Boundary.Projective.AffineSpace.topology
#print Boundary.Projective.frames
#print Boundary.Projective.frameMap

set_option pp.explicit true in
#check @Audit.grass_dimension
#print axioms Audit.grass_dimension
set_option pp.explicit true in
#check @Audit.affine_dimension
#print axioms Audit.affine_dimension
set_option pp.explicit true in
#check @Audit.initial_krull
#print axioms Audit.initial_krull
#check @Boundary.Projective.external_section
#print axioms Boundary.Projective.external_section
#check @Boundary.Projective.strict_exists
#print axioms Boundary.Projective.strict_exists
#check @Boundary.Projective.strict_in_range
#print axioms Boundary.Projective.strict_in_range
#check @Boundary.Projective.strict_interior
#print axioms Boundary.Projective.strict_interior
#check @Boundary.Projective.inside_encode
#print axioms Boundary.Projective.inside_encode
#check @Boundary.Projective.projected_continuous
#print axioms Boundary.Projective.projected_continuous
#check @Boundary.Projective.projected_inside
#print axioms Boundary.Projective.projected_inside
#check @Boundary.Projective.tree_interior_nonempty
#print axioms Boundary.Projective.tree_interior_nonempty
#check @Boundary.Projective.tree_closure
#print axioms Boundary.Projective.tree_closure
#check @Boundary.Projective.tree_regular
#print axioms Boundary.Projective.tree_regular
#check @Boundary.Projective.Chart.extend_tuple
#print axioms Boundary.Projective.Chart.extend_tuple
#check @Boundary.Projective.Chart.frame_pivot
#print axioms Boundary.Projective.Chart.frame_pivot
#check @Boundary.Projective.Chart.frame_free
#print axioms Boundary.Projective.Chart.frame_free
#check @Boundary.Projective.Chart.frame_one
#print axioms Boundary.Projective.Chart.frame_one
#check @Boundary.Projective.Chart.frame_entry
#print axioms Boundary.Projective.Chart.frame_entry
#check @Boundary.Projective.Chart.frame_nonzero
#print axioms Boundary.Projective.Chart.frame_nonzero
#check @Boundary.Projective.Chart.param_mem
#print axioms Boundary.Projective.Chart.param_mem
#check @Boundary.Projective.Chart.param_affine
#print axioms Boundary.Projective.Chart.param_affine
#check @Boundary.Projective.Chart.recover
#print axioms Boundary.Projective.Chart.recover
#check @Boundary.Projective.Chart.param_injective
#print axioms Boundary.Projective.Chart.param_injective
#check @Boundary.Projective.Chart.factor
#print axioms Boundary.Projective.Chart.factor
#check @Boundary.Projective.Chart.range_param
#print axioms Boundary.Projective.Chart.range_param
#check @Boundary.Projective.Chart.pivot_of_mem
#print axioms Boundary.Projective.Chart.pivot_of_mem
#check @Boundary.Projective.Chart.cover
#print axioms Boundary.Projective.Chart.cover
#check @Boundary.Projective.Chart.coords_param
#print axioms Boundary.Projective.Chart.coords_param
#check @Boundary.Projective.Chart.chart_injective
#print axioms Boundary.Projective.Chart.chart_injective
#check @Boundary.Projective.Chart.image_chart
#print axioms Boundary.Projective.Chart.image_chart
#check @Boundary.Projective.Chart.chart_cover
#print axioms Boundary.Projective.Chart.chart_cover
#check @Boundary.Projective.Chart.eval_polynomial
#print axioms Boundary.Projective.Chart.eval_polynomial
#check @Boundary.Projective.Chart.eval_restrict
#print axioms Boundary.Projective.Chart.eval_restrict
#check @Boundary.Projective.Chart.restrict_onto
#print axioms Boundary.Projective.Chart.restrict_onto
#check @Boundary.Projective.Chart.restrict_ideal
#print axioms Boundary.Projective.Chart.restrict_ideal
#check @Boundary.Projective.Chart.ringEquiv
#print axioms Boundary.Projective.Chart.ringEquiv
#check @Boundary.Projective.Chart.normal
#print axioms Boundary.Projective.Chart.normal
#check @Boundary.Projective.Chart.coords_continuous
#print axioms Boundary.Projective.Chart.coords_continuous
#check @Boundary.Projective.Chart.real_embedding
#print axioms Boundary.Projective.Chart.real_embedding
#check @Boundary.Projective.Chart.real_charts
#print axioms Boundary.Projective.Chart.real_charts
#check @Boundary.Projective.Chart.atlas_inside
#print axioms Boundary.Projective.Chart.atlas_inside
#check @Boundary.Projective.AffineSpace.open_basic
#print axioms Boundary.Projective.AffineSpace.open_basic
#check @Boundary.Projective.AffineSpace.closed_zero
#print axioms Boundary.Projective.AffineSpace.closed_zero
#check @Boundary.Projective.AffineSpace.recover_closed
#print axioms Boundary.Projective.AffineSpace.recover_closed
#check @Boundary.Projective.AffineSpace.prime_ideal
#print axioms Boundary.Projective.AffineSpace.prime_ideal
#check @Boundary.Projective.AffineSpace.irreducible_zero
#print axioms Boundary.Projective.AffineSpace.irreducible_zero
#check @Boundary.Projective.AffineSpace.closedIso
#print axioms Boundary.Projective.AffineSpace.closedIso
#check @Boundary.Projective.AffineSpace.dimension
#print axioms Boundary.Projective.AffineSpace.dimension
#check @Boundary.Projective.Chart.complex_continuous
#print axioms Boundary.Projective.Chart.complex_continuous
#check @Boundary.Projective.Chart.complex_coords_open
#print axioms Boundary.Projective.Chart.complex_coords_open
#check @Boundary.Projective.Chart.complex_embedding
#print axioms Boundary.Projective.Chart.complex_embedding
#check @Boundary.Projective.Chart.dimension_of_cover
#print axioms Boundary.Projective.Chart.dimension_of_cover
#check @Boundary.Projective.Chart.grass_dimension
#print axioms Boundary.Projective.Chart.grass_dimension
#check @Boundary.Projective.eval_universalMinor
#print axioms Boundary.Projective.eval_universalMinor
#check @Boundary.Projective.eval_universal
#print axioms Boundary.Projective.eval_universal
#check @Boundary.Projective.frames_open
#print axioms Boundary.Projective.frames_open
#check @Boundary.Projective.frames_irreducible
#print axioms Boundary.Projective.frames_irreducible
#check @Boundary.Projective.frameMap_continuous
#print axioms Boundary.Projective.frameMap_continuous
#check @Boundary.Projective.frameMap_range
#print axioms Boundary.Projective.frameMap_range
#check @Boundary.Projective.grass_irreducible
#print axioms Boundary.Projective.grass_irreducible
#check @Boundary.Projective.Chart.complexify
#print axioms Boundary.Projective.Chart.complexify
#check @Boundary.Projective.Chart.polynomial_dense
#print axioms Boundary.Projective.Chart.polynomial_dense
#check @Boundary.Projective.Chart.param_closure
#print axioms Boundary.Projective.Chart.param_closure
#check @Boundary.Projective.Chart.generated
#print axioms Boundary.Projective.Chart.generated
#check @Boundary.Projective.patch_of_atlas
#print axioms Boundary.Projective.patch_of_atlas
#check @Boundary.Projective.initial_geometry
#print axioms Boundary.Projective.initial_geometry
#check @Boundary.Projective.initial_region
#print axioms Boundary.Projective.initial_region
#check @Boundary.Projective.initial_face
#print axioms Boundary.Projective.initial_face
#check @Boundary.Projective.initial_properties
#print axioms Boundary.Projective.initial_properties
#check @Boundary.Projective.initial_subspaces
#print axioms Boundary.Projective.initial_subspaces
#check @Boundary.Projective.every_initial
#print axioms Boundary.Projective.every_initial
#check @Boundary.Projective.unsigned_iff_atlases
#print axioms Boundary.Projective.unsigned_iff_atlases
