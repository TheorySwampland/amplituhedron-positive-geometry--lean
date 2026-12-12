import Boundary.NormalRecursion

/-! Separate audit for the usual A.2 normality convention. -/
attribute [local irreducible] Boundary.Positive Matrix.det
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

namespace Audit

open Boundary Boundary.Affine Boundary.Normal

theorem normal_succ (n : ℕ) (P : Variety Idx) (S : Set Coord) :
    NormalRequired (n+1) P S ↔ FiniteSigns S ∧ NormalOnReal P ∧
      ∀ Q, Component P S Q → NormalRequired n Q (induced P S Q) := Iff.rfl

end Audit

#check @Audit.normal_succ
#print axioms Audit.normal_succ

#print Boundary.Normal.CoordinateRing
#print Boundary.Normal.atRealPoint
#print Boundary.Normal.LocalRingAt
#print Boundary.Normal.coefficientConj
#print Boundary.Normal.realPoly
#print Boundary.Normal.NonNormalAt
#print Boundary.Normal.NormalOnReal
#print Boundary.Normal.NormalRequired
#print Boundary.Normal.NormalTest

#check @Boundary.Transversal.pairForm_vanishes
#print axioms Boundary.Transversal.pairForm_vanishes
#check @Boundary.Transversal.pencil_square
#print axioms Boundary.Transversal.pencil_square
#check @Boundary.Normal.regular_of_square
#print axioms Boundary.Normal.regular_of_square
#check @Boundary.Normal.not_normal_of_negative_square
#print axioms Boundary.Normal.not_normal_of_negative_square
#check @Boundary.Normal.not_normal_local
#print axioms Boundary.Normal.not_normal_local
#check @Boundary.Normal.maximal_atRealPoint
#print axioms Boundary.Normal.maximal_atRealPoint
#check @Boundary.Normal.atRealPoint_conj
#print axioms Boundary.Normal.atRealPoint_conj
#check @Boundary.Normal.realPoly_fixed
#print axioms Boundary.Normal.realPoly_fixed
#check @Boundary.Normal.not_normal_real_square
#print axioms Boundary.Normal.not_normal_real_square
#check @Boundary.Normal.not_normal_of_fractions
#print axioms Boundary.Normal.not_normal_of_fractions
#check @Boundary.Normal.rational_pencil
#print axioms Boundary.Normal.rational_pencil
#check @Boundary.Normal.exists_top_coord
#print axioms Boundary.Normal.exists_top_coord
#check @Boundary.Normal.nonnormal_of_generators
#print axioms Boundary.Normal.nonnormal_of_generators
#check @Boundary.Normal.fourth_non_normal
#print axioms Boundary.Normal.fourth_non_normal
#check @Boundary.Normal.open_non_normal
#print axioms Boundary.Normal.open_non_normal
#check @Boundary.Normal.normal_at_fourth
#print axioms Boundary.Normal.normal_at_fourth
#check @Boundary.Normal.normal_test_fails
#print axioms Boundary.Normal.normal_test_fails
#check @Boundary.Normal.normal_failure_near
#print axioms Boundary.Normal.normal_failure_near
#check @Boundary.Normal.normal_counterexample
#print axioms Boundary.Normal.normal_counterexample
#check @Boundary.Normal.normal_failure
#print axioms Boundary.Normal.normal_failure
