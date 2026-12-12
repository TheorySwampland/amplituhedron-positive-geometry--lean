import Boundary.Global

/-! Use the global dimension of the actual complex projective point space. -/
attribute [local irreducible] Boundary.Positive Matrix.det
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

namespace Audit

open Boundary Boundary.Pivot Boundary.Pivot.Plucker

theorem global_zero (B : Mat 8 8 ℝ) (V : Cone) (S : Set Plane) :
    GlobalRequired B 0 V S ↔ RegionAt B V.val S 0 := Iff.rfl

theorem global_successor (B : Mat 8 8 ℝ) (n : ℕ) (V : Cone) (S : Set Plane) :
    GlobalRequired B (n+1) V S ↔ RegionAt B V.val S (n+1) ∧
      ∀ W, DivisorAt B n V S W → GlobalRequired B n W (subregion B V.val S W.val) := Iff.rfl

end Audit

#check @Audit.global_zero
#print axioms Audit.global_zero
#check @Audit.global_successor
#print axioms Audit.global_successor

#print Boundary.Data
#print Boundary.Positive
#print Boundary.Nonnegative
#print Boundary.SourceFrame
#print Boundary.GenericPositive
#print Boundary.RealZariskiOpen
#print Boundary.EverySize
#print Boundary.Pivot.Plane
#print Boundary.Pivot.rowSpace
#print Boundary.Pivot.amplituhedron
#print Boundary.Affine.ri
#print Boundary.Affine.HomogeneousUnion
#print irreducibleComponents
#print topologicalKrullDim
#print Boundary.Pivot.Plucker.Cone
#print Boundary.Pivot.Plucker.grass
#print Boundary.Pivot.Plucker.IntegralSet
#print Boundary.Pivot.Plucker.projectiveDim
#print Boundary.Pivot.Plucker.delta
#print Boundary.Pivot.Plucker.homogeneousAt
#print Boundary.Pivot.Plucker.ProjectivePoint
#print Boundary.Pivot.Plucker.ProjectivePoint.basic
#print Boundary.Pivot.Plucker.ProjectivePoint.points
#print Boundary.Pivot.Plucker.realPart
#print Boundary.Pivot.Plucker.realBoundary
#print Boundary.Pivot.Plucker.ambientFrames
#print Boundary.Pivot.Plucker.projClosure
#print Boundary.Pivot.Plucker.algebraicBoundary
#print Boundary.Pivot.Plucker.subregion
#print Boundary.Pivot.Plucker.ProjectiveSigns
#print Boundary.Pivot.Plucker.RegionAt
#print Boundary.Pivot.Plucker.IsProjectiveComponent
#print Boundary.Pivot.Plucker.DivisorAt
#print Boundary.Pivot.Plucker.GlobalRequired
#print Boundary.Pivot.Plucker.Restriction
#print Boundary.Pivot.Plucker.GlobalTest

#check @Boundary.Pivot.Plucker.meets_some_chart
#print axioms Boundary.Pivot.Plucker.meets_some_chart
#check @Boundary.Pivot.Plucker.irreducible_univ
#print axioms Boundary.Pivot.Plucker.irreducible_univ
#check @Boundary.Pivot.Plucker.height_compact_lower
#print axioms Boundary.Pivot.Plucker.height_compact_lower
#check @Boundary.Pivot.Plucker.compact_chartPrime
#print axioms Boundary.Pivot.Plucker.compact_chartPrime
#check @Boundary.Pivot.Plucker.cone_coheight_le
#print axioms Boundary.Pivot.Plucker.cone_coheight_le
#check @Boundary.Pivot.Plucker.cone_height_le
#print axioms Boundary.Pivot.Plucker.cone_height_le
#check @Boundary.Pivot.Plucker.height_child
#print axioms Boundary.Pivot.Plucker.height_child
#check @Boundary.Pivot.Plucker.ProjectivePoint.closedOrderIso
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.closedOrderIso
#check @Boundary.Pivot.Plucker.ProjectivePoint.dimension_eq
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.dimension_eq
#check @Boundary.Pivot.Plucker.ProjectivePoint.dimension_cone
#print axioms Boundary.Pivot.Plucker.ProjectivePoint.dimension_cone
#check @Boundary.Pivot.Plucker.grass_dimension
#print axioms Boundary.Pivot.Plucker.grass_dimension
#check @Boundary.Pivot.Plucker.initial_chart
#print axioms Boundary.Pivot.Plucker.initial_chart
#check @Boundary.Pivot.Plucker.Restriction.descend
#print axioms Boundary.Pivot.Plucker.Restriction.descend
#check @Boundary.Pivot.Plucker.GlobalRequired.restrict
#print axioms Boundary.Pivot.Plucker.GlobalRequired.restrict
#check @Boundary.Pivot.Plucker.global_to_affine
#print axioms Boundary.Pivot.Plucker.global_to_affine
#check @Boundary.Pivot.Plucker.global_near
#print axioms Boundary.Pivot.Plucker.global_near
#check @Boundary.Pivot.Plucker.global_open_family
#print axioms Boundary.Pivot.Plucker.global_open_family
#check @Boundary.Pivot.Plucker.global_counterexample
#print axioms Boundary.Pivot.Plucker.global_counterexample
#check @Boundary.Pivot.Plucker.global_failure
#print axioms Boundary.Pivot.Plucker.global_failure
#check @Boundary.Pivot.Plucker.global_transfer
#print axioms Boundary.Pivot.Plucker.global_transfer
