import Boundary.ComponentTest
import Boundary.PlanePoint
import Boundary.Spectrum

/-! Audit the projective formulations independently of the affine statement file. -/
attribute [local irreducible] Boundary.Positive Matrix.det
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

namespace Audit

open Boundary Boundary.Affine Boundary.Pivot Boundary.Pivot.Plucker

theorem affine_succ {ι : Type} (n : ℕ) (P : Variety ι) (S : Set (Point ι)) :
    Required (n + 1) P S ↔ RegularRegion P S (n + 1) ∧
      ∀ Q, Component P S Q → Required n Q (induced P S Q) := Iff.rfl

theorem plane_succ (B : Mat 8 8 ℝ) (n : ℕ) (V : Set CFrame) (S : Set Plane) :
    RequiredOnPlanes B (n+1) V S ↔ RegionAt B V S (n+1) ∧
      ∀ W, IsProjectiveComponent W (algebraicBoundary B V S) → HasDimension W n →
        RequiredOnPlanes B n W (subregion B V S W) := Iff.rfl

end Audit

#check @Audit.affine_succ
#print axioms Audit.affine_succ
#check @Audit.plane_succ
#print axioms Audit.plane_succ

#print Boundary.Pivot.Plane
#print Boundary.Pivot.FullFrame
#print Boundary.Pivot.plane
#print Boundary.Pivot.amplituhedron
#print Boundary.Pivot.graphPoint
#print Boundary.Pivot.Plucker.Label
#print Boundary.Pivot.Plucker.delta
#print Boundary.Pivot.Plucker.Full
#print Boundary.Pivot.Plucker.homogeneousAt
#print Boundary.Pivot.Plucker.RealRatios
#print Boundary.Pivot.Plucker.ProjectivePoint
#print Boundary.Pivot.Plucker.projClosure
#print Boundary.Pivot.Plucker.IntegralSet
#print Boundary.Pivot.Plucker.MaximalComponent
#print Boundary.Pivot.Plucker.realPart
#print Boundary.Pivot.Plucker.ProjectiveSigns
#print Boundary.Pivot.Plucker.HasDimension
#print Boundary.Pivot.Plucker.realBoundary
#print Boundary.Pivot.Plucker.algebraicBoundary
#print Boundary.Pivot.Plucker.subregion
#print Boundary.Pivot.Plucker.RegionAt
#print Boundary.Pivot.Plucker.IsProjectiveComponent
#print Boundary.Pivot.Plucker.PlaneTest
#print Boundary.Affine.HomogeneousUnion

#check @Boundary.Affine.coordinate_ring_dimension
#print axioms Boundary.Affine.coordinate_ring_dimension
#check @Boundary.Affine.minimal_iff_irreducible_component
#print axioms Boundary.Affine.minimal_iff_irreducible_component
#check @Boundary.Affine.Component.spectrum
#print axioms Boundary.Affine.Component.spectrum
#check @Boundary.Affine.HomogeneousUnion.finiteSigns_graph
#print axioms Boundary.Affine.HomogeneousUnion.finiteSigns_graph
#check @Boundary.Affine.ri_subtype
#print axioms Boundary.Affine.ri_subtype
#check @Boundary.Affine.closure_ri_subtype
#print axioms Boundary.Affine.closure_ri_subtype
#check @Boundary.Affine.ri_preimage
#print axioms Boundary.Affine.ri_preimage
#check @Boundary.Affine.closure_ri_preimage
#print axioms Boundary.Affine.closure_ri_preimage
#check @Boundary.Affine.atlas_preimage
#print axioms Boundary.Affine.atlas_preimage
#check @Boundary.Affine.atlas_of_euclidean
#print axioms Boundary.Affine.atlas_of_euclidean
#check @Boundary.Affine.boundary_preimage
#print axioms Boundary.Affine.boundary_preimage
#check @Boundary.Affine.induced_preimage
#print axioms Boundary.Affine.induced_preimage
#check @Boundary.Affine.regularRegion_preimage
#print axioms Boundary.Affine.regularRegion_preimage
#check @Boundary.Pivot.plane_quotient
#print axioms Boundary.Pivot.plane_quotient
#check @Boundary.Pivot.graphPoint_isOpenEmbedding
#print axioms Boundary.Pivot.graphPoint_isOpenEmbedding
#check @Boundary.Pivot.graphPoint_preimage_amplituhedron
#print axioms Boundary.Pivot.graphPoint_preimage_amplituhedron
#check @Boundary.Pivot.graphPoint_contains_central_iff
#print axioms Boundary.Pivot.graphPoint_contains_central_iff
#check @Boundary.Pivot.Plucker.homogeneous_extension
#print axioms Boundary.Pivot.Plucker.homogeneous_extension
#check @Boundary.Pivot.Plucker.graph_preimage_projClosure
#print axioms Boundary.Pivot.Plucker.graph_preimage_projClosure
#check @Boundary.Pivot.Plucker.projective_affine_trace
#print axioms Boundary.Pivot.Plucker.projective_affine_trace
#check @Boundary.Pivot.Plucker.compactify_chart_ideal
#print axioms Boundary.Pivot.Plucker.compactify_chart_ideal
#check @Boundary.Pivot.Plucker.component_of_minimal_prime
#print axioms Boundary.Pivot.Plucker.component_of_minimal_prime
#check @Boundary.Pivot.Plucker.actual_component
#print axioms Boundary.Pivot.Plucker.actual_component
#check @Boundary.Pivot.Plucker.homogeneousAt_eq_iff
#print axioms Boundary.Pivot.Plucker.homogeneousAt_eq_iff
#check @Boundary.Pivot.Plucker.MaximalComponent.mem_components
#print axioms Boundary.Pivot.Plucker.MaximalComponent.mem_components
#check @Boundary.Pivot.Plucker.real_factor
#print axioms Boundary.Pivot.Plucker.real_factor
#check @Boundary.Pivot.Plucker.all_real_points
#print axioms Boundary.Pivot.Plucker.all_real_points
#check @Boundary.Pivot.Plucker.realPart_full
#print axioms Boundary.Pivot.Plucker.realPart_full
#check @Boundary.Pivot.Plucker.same_plane_iff
#print axioms Boundary.Pivot.Plucker.same_plane_iff
#check @Boundary.Pivot.Plucker.ProjectivePoint.real_equiv
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.real_equiv
#check @Boundary.Pivot.Plucker.ProjectiveSigns.pullback
#print axioms Boundary.Pivot.Plucker.ProjectiveSigns.pullback
#check @Boundary.Pivot.Plucker.RegionAt.restrict
#print axioms Boundary.Pivot.Plucker.RegionAt.restrict
#check @Boundary.Pivot.Plucker.restrict_required
#print axioms Boundary.Pivot.Plucker.restrict_required
#check @Boundary.Pivot.Plucker.projective_near
#print axioms Boundary.Pivot.Plucker.projective_near
#check @Boundary.Pivot.Plucker.projective_fixed_failure
#print axioms Boundary.Pivot.Plucker.projective_fixed_failure
#check @Boundary.Pivot.Plucker.RequiredOnPlanes.toFrame
#print axioms Boundary.Pivot.Plucker.RequiredOnPlanes.toFrame
#check @Boundary.Pivot.Plucker.planes_near
#print axioms Boundary.Pivot.Plucker.planes_near
#check @Boundary.Pivot.Plucker.planes_in_every_open
#print axioms Boundary.Pivot.Plucker.planes_in_every_open
#check @Boundary.Pivot.Plucker.planes_failure
#print axioms Boundary.Pivot.Plucker.planes_failure
#check @Boundary.Pivot.Plucker.planes_transfer
#print axioms Boundary.Pivot.Plucker.planes_transfer
