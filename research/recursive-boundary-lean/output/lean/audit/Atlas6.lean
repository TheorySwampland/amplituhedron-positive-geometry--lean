import Boundary.Atlas6

/-! Final audit of the fixed-coordinate, ordered-minor, subtype-topology test. -/

attribute [local irreducible] Boundary.Positive Matrix.det
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

namespace Audit

open Boundary Boundary.Pivot Boundary.Pivot.Plucker Boundary.ABL

theorem region_zero (X : Cone) (S : Set Plane) :
    Recursive 0 X S ↔ Region 0 X S ∧ Subsingleton (ProjectivePoint X.val) ∧ S = real X :=
  Iff.rfl

theorem region_successor (n : ℕ) (X : Cone) (S : Set Plane) :
    Recursive (n+1) X S ↔ Region (n+1) X S ∧
      ∀ Y, child X S Y n → Recursive n Y (boundaryPiece X S Y) := Iff.rfl

end Audit

#print Boundary.Mat
#print Boundary.Data
#print Boundary.RealZariskiOpen
#print Boundary.entries
#print Boundary.Positive
#print Boundary.EverySize
#print Boundary.GenericPositive
#print Boundary.Pivot.Plane
#print Boundary.Pivot.rowSpace
#print Boundary.Pivot.FullFrame
#print Boundary.Pivot.plane
#print Boundary.Pivot.amplituhedron
#print Boundary.Affine.HomogeneousUnion
#print irreducibleComponents
#print topologicalKrullDim
#print Boundary.Pivot.Plucker.Label
#print Boundary.Pivot.Plucker.Ordered
#print Boundary.Pivot.Plucker.delta
#print Boundary.Pivot.Plucker.orderedMinors
#print Boundary.Pivot.Plucker.OrderedSigns
#print Boundary.Pivot.Plucker.Full
#print Boundary.Pivot.Plucker.homogeneousAt
#print Boundary.Pivot.Plucker.ProjectivePoint
#print Boundary.Pivot.Plucker.ProjectivePoint.points
#print Boundary.Pivot.Plucker.ProjectivePoint.basic
#print Boundary.Pivot.Plucker.projClosure
#print Boundary.Pivot.Plucker.IntegralSet
#print Boundary.Pivot.Plucker.Cone
#print Boundary.Pivot.Plucker.grass
#print Boundary.Pivot.Plucker.realPart
#print Boundary.ABL.inside
#print Boundary.ABL.regularize
#print Boundary.ABL.real
#print Boundary.ABL.boundarySet
#print Boundary.ABL.algebraicSet
#print Boundary.ABL.boundaryPiece
#print Boundary.ABL.child
#print Boundary.ABL.Region
#print Boundary.ABL.Recursive
#print Boundary.ABL.tree
#print Boundary.ABL.RegionTest

#check @Audit.region_zero
#print axioms Audit.region_zero
#check @Audit.region_successor
#print axioms Audit.region_successor

#check @Boundary.sourceFrame_iff_finrank
#print axioms Boundary.sourceFrame_iff_finrank
#check @Boundary.Pivot.plane_quotient
#print axioms Boundary.Pivot.plane_quotient
#check @Boundary.Pivot.graphPoint_isOpenEmbedding
#print axioms Boundary.Pivot.graphPoint_isOpenEmbedding

#check @Boundary.Pivot.Plucker.homogeneous_action
#print axioms Boundary.Pivot.Plucker.homogeneous_action
#check @Boundary.Pivot.Plucker.eval_action
#print axioms Boundary.Pivot.Plucker.eval_action
#check @Boundary.Pivot.Plucker.eval_pull
#print axioms Boundary.Pivot.Plucker.eval_pull
#check @Boundary.Pivot.Plucker.move_closure
#print axioms Boundary.Pivot.Plucker.move_closure
#check @Boundary.Pivot.Plucker.coneAction
#print axioms Boundary.Pivot.Plucker.coneAction
#check @Boundary.Pivot.Plucker.move_dimension
#print axioms Boundary.Pivot.Plucker.move_dimension
#check @Boundary.Pivot.Plucker.move_component
#print axioms Boundary.Pivot.Plucker.move_component
#check @Boundary.Pivot.Plucker.realPart_change
#print axioms Boundary.Pivot.Plucker.realPart_change
#check @Boundary.Pivot.Plucker.representatives_change
#print axioms Boundary.Pivot.Plucker.representatives_change
#check @Boundary.Pivot.Plucker.algebraicBoundary_change
#print axioms Boundary.Pivot.Plucker.algebraicBoundary_change
#check @Boundary.Pivot.Plucker.subregion_change
#print axioms Boundary.Pivot.Plucker.subregion_change
#check @Boundary.Pivot.Plucker.DivisorAt.change
#print axioms Boundary.Pivot.Plucker.DivisorAt.change
#check @Boundary.Pivot.Plucker.GlobalRequired.in_basis
#print axioms Boundary.Pivot.Plucker.GlobalRequired.in_basis
#check @Boundary.Pivot.Plucker.StandardTest.toGlobal
#print axioms Boundary.Pivot.Plucker.StandardTest.toGlobal
#check @Boundary.Pivot.Plucker.standard_failure
#print axioms Boundary.Pivot.Plucker.standard_failure
#check @Boundary.Pivot.Plucker.OrderedSigns.projective
#print axioms Boundary.Pivot.Plucker.OrderedSigns.projective

#check @Boundary.ABL.inside_eq
#print axioms Boundary.ABL.inside_eq
#check @Boundary.ABL.regularize_eq
#print axioms Boundary.ABL.regularize_eq
#check @Boundary.ABL.algebraicSet_eq
#print axioms Boundary.ABL.algebraicSet_eq
#check @Boundary.ABL.boundaryPiece_eq
#print axioms Boundary.ABL.boundaryPiece_eq
#check @Boundary.ABL.child_iff
#print axioms Boundary.ABL.child_iff
#check @Boundary.ABL.Region.forget
#print axioms Boundary.ABL.Region.forget
#check @Boundary.ABL.Recursive.forget
#print axioms Boundary.ABL.Recursive.forget
#check @Boundary.ABL.tree_eq
#print axioms Boundary.ABL.tree_eq
#check @Boundary.ABL.RegionTest.toStandard
#print axioms Boundary.ABL.RegionTest.toStandard
#check @Boundary.ABL.near_sample
#print axioms Boundary.ABL.near_sample
#check @Boundary.ABL.sample_fails
#print axioms Boundary.ABL.sample_fails
#check @Boundary.ABL.open_family
#print axioms Boundary.ABL.open_family
#check @Boundary.ABL.counterexample
#print axioms Boundary.ABL.counterexample
#check @Boundary.ABL.no_generic_open
#print axioms Boundary.ABL.no_generic_open
#check @Boundary.ABL.transfer
#print axioms Boundary.ABL.transfer
