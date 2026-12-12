/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file ../license/TauCeti-LICENSE.
Authors: The Tau Ceti contributors

Modified for this project. Restricted to four-dimensional subspaces of real
eight-space, using the quotient-topological carrier Boundary.Pivot.Plane.
Extracted from TauCeti/Topology/Grassmannian/Basic.lean, lines 204–232,
commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
-/
import Boundary.PivotTopology
import Mathlib.RingTheory.Grassmannian

/-!
# Agreement with the quotient Grassmannian

Only the underlying points are compared. The frame quotient supplies the
topology used in the real argument.
-/

noncomputable section

namespace Boundary.Pivot

private theorem rankAtStalk_quotient (W : Submodule ℝ (Fin 8 → ℝ)) (p : PrimeSpectrum ℝ) :
    Module.rankAtStalk ((Fin 8 → ℝ) ⧸ W) p = 8 - Module.finrank ℝ W := by
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    Submodule.finrank_quotient, Module.finrank_fin_fun]

/-- The chart carrier identifies with Mathlib's rank-four quotient points. -/
def planeEquivGrassmannian : Plane ≃ Module.Grassmannian ℝ (Fin 8 → ℝ) 4 where
  toFun V :=
    { toSubmodule := V.space
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq := fun p => by rw [rankAtStalk_quotient, V.dimension] }
  invFun W := ⟨W.toSubmodule, by
    have hW := W.rankAtStalk_eq (Nonempty.some inferInstance)
    rw [rankAtStalk_quotient] at hW
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem planeEquivGrassmannian_toSubmodule (V : Plane) :
    (planeEquivGrassmannian V).toSubmodule = V.space := rfl

end Boundary.Pivot
