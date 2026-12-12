/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file ../license/TauCeti-LICENSE.
Authors: The Tau Ceti contributors

The conversion of a subspace of given dimension into a quotient Grassmannian
point below adapts TauCeti/Topology/Grassmannian/Basic.lean, lines 204–232,
commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, to complex four-planes.
-/
import Boundary.PluckerEquation
import Boundary.PointDimension
import Mathlib.RingTheory.Grassmannian

/-!
# Complex points of the ambient Grassmannian

A nonzero system of homogeneous frame coordinates specifies exactly one
four-dimensional complex row space. Recover the space from the single-column
replacement matrix at any nonvanishing pivot.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix Set

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

def spanRowsC (Y : CFrame) : Submodule ℂ (Fin 8 → ℂ) :=
  Submodule.span ℂ (Set.range Y.row)

theorem full_iff_finrankC (Y : CFrame) :
    Full Y ↔ Module.finrank ℂ (spanRowsC Y) = 4 := by
  rw [spanRowsC, Matrix.finrank_span_range_row]
  constructor
  · rintro ⟨I,hI⟩
    have h := Y.rank_submatrix_le id I
    rw [Matrix.rank_of_det_ne_zero hI, Fintype.card_fin] at h
    exact le_antisymm (by simpa using Y.rank_le_card_height) h
  · intro hr
    obtain ⟨I,-,hI⟩ := (rank_iff_ordered_minor Y).mp hr
    exact ⟨I,hI⟩

theorem spanRowsC_le_iff {A B : CFrame} :
    spanRowsC A ≤ spanRowsC B ↔ ∃ U : Mat 4 4 ℂ, U * B = A := by
  rw [spanRowsC, spanRowsC, Submodule.span_le, ← range_vecMulLinear]
  constructor
  · intro h
    have h' : ∀ i, ∃ v, B.vecMulLinear v = A.row i := fun i => h ⟨i,rfl⟩
    choose u hu using h'
    refine ⟨Matrix.of u, ?_⟩
    ext i j
    exact congrFun (hu i) j
  · rintro ⟨U,rfl⟩ _ ⟨i,rfl⟩
    exact ⟨U.row i,rfl⟩

theorem spanRowsC_iff_conditions {Y Z : CFrame} (hy : Full Y) (hz : Full Z) :
    spanRowsC Y = spanRowsC Z ↔ homogeneousAt Y = homogeneousAt Z := by
  rw [homogeneousAt_eq_iff hz]
  constructor
  · intro he
    obtain ⟨U,hu⟩ := spanRowsC_le_iff.mp he.le
    have h : delta Y = U.det • delta Z := by rw [← hu, delta_mul_left]
    refine ⟨U.det,?_,h⟩
    intro hdet
    exact hy.delta_ne (by rw [h,hdet,zero_smul])
  · rintro ⟨t,-,ht⟩
    apply Submodule.eq_of_le_of_finrank_eq _ (((full_iff_finrankC Y).mp hy).trans
      ((full_iff_finrankC Z).mp hz).symm)
    obtain ⟨I,hI⟩ := hy
    let P := (Y.submatrix id I).adjugate
    have hp : IsUnit P.det := by
      dsimp [P]
      rw [isUnit_iff_ne_zero, Matrix.det_adjugate]
      exact pow_ne_zero _ hI
    have he : P * Y = (t • (Z.submatrix id I).adjugate) * Z := by
      rw [Matrix.smul_mul]
      change (Y.submatrix id I).adjugate * Y = _
      rw [← reconstruct_delta, ← reconstruct_delta, ht]
      rfl
    refine spanRowsC_le_iff.mpr ⟨P⁻¹ * (t • (Z.submatrix id I).adjugate),?_⟩
    rw [Matrix.mul_assoc,← he,Matrix.nonsing_inv_mul_cancel_left _ _ hp]

abbrev FourSpace := {W : Submodule ℂ (Fin 8 → ℂ) // Module.finrank ℂ W = 4}

private theorem quotient_rankC (W : Submodule ℂ (Fin 8 → ℂ)) (p : PrimeSpectrum ℂ) :
    Module.rankAtStalk ((Fin 8 → ℂ) ⧸ W) p = 8 - Module.finrank ℂ W := by
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    Submodule.finrank_quotient, Module.finrank_fin_fun]

def fourSpaceEquiv : FourSpace ≃ Module.Grassmannian ℂ (Fin 8 → ℂ) 4 where
  toFun V :=
    { toSubmodule := V.val
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq := fun p => by rw [quotient_rankC,V.property] }
  invFun W := ⟨W.toSubmodule, by
    have hW := W.rankAtStalk_eq (Nonempty.some inferInstance)
    rw [quotient_rankC] at hW
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace ProjectivePoint

variable {V : Set CFrame}

def repFrame (x : ProjectivePoint V) : CFrame := x.represented.choose

theorem repFrame_spec (x : ProjectivePoint V) :
    x.repFrame ∈ V ∧ Full x.repFrame ∧ x.conditions = homogeneousAt x.repFrame :=
  x.represented.choose_spec

def fourSpace (x : ProjectivePoint V) : FourSpace :=
  ⟨spanRowsC x.repFrame,(full_iff_finrankC _).mp x.repFrame_spec.2.1⟩

theorem fourSpace_eq (x : ProjectivePoint V) {Y : CFrame} (hy : Full Y)
    (he : x.conditions = homogeneousAt Y) : x.fourSpace.val = spanRowsC Y :=
  (spanRowsC_iff_conditions x.repFrame_spec.2.1 hy).mpr (x.repFrame_spec.2.2.symm.trans he)

theorem fourSpace_injective (V : Set CFrame) : Function.Injective (fourSpace (V := V)) := by
  intro x y he
  apply ext_conditions
  rw [x.repFrame_spec.2.2,y.repFrame_spec.2.2]
  exact (spanRowsC_iff_conditions x.repFrame_spec.2.1 y.repFrame_spec.2.1).mp
    (congrArg Subtype.val he)

theorem fourSpace_surjective : Function.Surjective (fourSpace (V := grass.val)) := by
  intro V
  let e := Module.finBasisOfFinrankEq ℂ V.val V.property
  let Y : CFrame := Matrix.of fun i => (e i).val
  have h : spanRowsC Y = V.val := by
    have he := congrArg (Submodule.map V.val.subtype) e.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at he
    exact he
  have hy : Full Y := (full_iff_finrankC Y).mpr (by rw [h,V.property])
  let x : ProjectivePoint grass.val :=
    ⟨homogeneousAt Y,⟨Y,Set.mem_univ _,hy,rfl⟩⟩
  exact ⟨x,Subtype.ext ((fourSpace_eq x hy rfl).trans h)⟩

/-- An equivalence of point sets. The Zariski topology on the domain is
specified by homogeneous equations, independently of this equivalence. -/
def complexGrassmannian :
    ProjectivePoint grass.val ≃ Module.Grassmannian ℂ (Fin 8 → ℂ) 4 :=
  (Equiv.ofBijective fourSpace ⟨fourSpace_injective _,fourSpace_surjective⟩).trans
    fourSpaceEquiv

theorem complexGrassmannian_span (x : ProjectivePoint grass.val)
    {Y : CFrame} (hy : Full Y) (he : x.conditions = homogeneousAt Y) :
    (complexGrassmannian x).toSubmodule = spanRowsC Y :=
  fourSpace_eq x hy he

end ProjectivePoint
end Boundary.Pivot.Plucker
