import Boundary.Cone
import Boundary.HomogeneousPoint

/-!
# A linear action on all alternating Plücker coordinates

The determinant of each selected submatrix of a right product is
computed by Cauchy–Binet. The formula remains true for repeated or
unsorted target columns and when the frame has deficient rank.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix MvPolynomial Set
open OAI.Problem336.CauchyBinet

attribute [local irreducible] Matrix.det Matrix.inv

abbrev BasisMatrix := Mat 8 8 ℂ

def actionTerm (B : BasisMatrix) (I : Label) (s : Finset (Fin 8)) : HPoly :=
  if hs : s.card = 4 then
    C (B.submatrix (s.orderEmbOfFin hs) I).det * X (s.orderEmbOfFin hs : Label)
  else 0

def actionPolynomial (B : BasisMatrix) (I : Label) : HPoly :=
  ∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4, actionTerm B I s

theorem homogeneous_action (B : BasisMatrix) (I : Label) :
    (actionPolynomial B I).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ 1 ?_
  intro s hs
  rw [actionTerm, dif_pos (Finset.mem_powersetCard.mp hs).2]
  exact isHomogeneous_C_mul_X _ _

theorem eval_action (B : BasisMatrix) (Y : CFrame) (I : Label) :
    eval (delta Y) (actionPolynomial B I) = delta (Y * B) I := by
  change eval (delta Y) (actionPolynomial B I) = (Y * B.submatrix id I).det
  rw [actionPolynomial,map_sum,det_mul_eq_sum_principal_minors,Fintype.card_fin]
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hk := (Finset.mem_powersetCard.mp hs).2
  let e := (s.orderIsoOfFin hk).toEquiv
  let J : Label := s.orderEmbOfFin hk
  rw [actionTerm,dif_pos hk,map_mul,eval_C,eval_X,delta,← Matrix.det_submatrix_equiv_self e,
    ← Matrix.det_mul]
  exact congrArg Matrix.det
    (Matrix.submatrix_mul (B.submatrix id I) Y J id J Function.bijective_id).symm

def pull (B : BasisMatrix) : HPoly →ₐ[ℂ] HPoly := aeval (actionPolynomial B)

theorem homogeneous_pull {d : ℕ} {F : HPoly} (hf : F.IsHomogeneous d) (B : BasisMatrix) :
    (pull B F).IsHomogeneous d := by
  simpa only [pull, one_mul] using hf.aeval (actionPolynomial B) (homogeneous_action B)

theorem eval_pull (B : BasisMatrix) (Y : CFrame) (F : HPoly) :
    eval (delta Y) (pull B F) = eval (delta (Y * B)) F := by
  have he : (fun i => aeval (delta Y) (actionPolynomial B i)) = delta (Y * B) :=
    funext (eval_action B Y)
  exact (comp_aeval_apply (actionPolynomial B) (aeval (delta Y)) F).trans
    (congrArg (fun v => aeval v F) he)

def move (B : BasisMatrix) (T : Set CFrame) : Set CFrame := (fun Y => Y * B) '' T

theorem vanishes_move (B : BasisMatrix) (T : Set CFrame) (F : HPoly) :
    Vanishes (move B T) F ↔ Vanishes T (pull B F) := by
  constructor
  · intro h Y hy
    rw [eval_pull]
    exact h _ ⟨Y,hy,rfl⟩
  · rintro h _ ⟨Y,hy,rfl⟩
    exact (eval_pull B Y F).symm.trans (h Y hy)

theorem move_mono (B : BasisMatrix) : Monotone (move B) :=
  fun _ _ h => Set.image_mono h

theorem move_cancel {B : BasisMatrix} (h : B.det ≠ 0) (T : Set CFrame) :
    move B⁻¹ (move B T) = T := by
  ext x
  constructor
  · rintro ⟨_, ⟨Y,hy,rfl⟩, rfl⟩
    change Y * B * B⁻¹ ∈ T
    rwa [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)]
  · intro hx
    exact ⟨x * B,⟨x,hx,rfl⟩,Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)⟩

theorem move_cancel' {B : BasisMatrix} (h : B.det ≠ 0) (T : Set CFrame) :
    move B (move B⁻¹ T) = T := by
  ext x
  constructor
  · rintro ⟨_, ⟨Y,hy,rfl⟩, rfl⟩
    change Y * B⁻¹ * B ∈ T
    rwa [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)]
  · intro hx
    exact ⟨x * B⁻¹,⟨x,hx,rfl⟩,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)⟩

theorem move_closure_le (B : BasisMatrix) (T : Set CFrame) :
    move B (projClosure T) ⊆ projClosure (move B T) := by
  rintro _ ⟨Y,hy,rfl⟩ d F hf hv
  rw [← eval_pull]
  exact hy d _ (homogeneous_pull hf B) ((vanishes_move B T F).mp hv)

theorem move_closure {B : BasisMatrix} (h : B.det ≠ 0) (T : Set CFrame) :
    move B (projClosure T) = projClosure (move B T) := by
  refine Subset.antisymm (move_closure_le _ _) ?_
  have hh := move_mono B (move_closure_le B⁻¹ (move B T))
  rwa [move_cancel' h,move_cancel h] at hh

theorem full_mul {Y : CFrame} (hy : Full Y) {B : BasisMatrix} (h : B.det ≠ 0) :
    Full (Y * B) := by
  obtain ⟨I,hI⟩ := hy
  have hr : (Y * B).rank = 4 := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero B Y h]
    have hl := Y.rank_submatrix_le id I
    rw [Matrix.rank_of_det_ne_zero (show (Y.submatrix id I).det ≠ 0 from hI),
      Fintype.card_fin] at hl
    exact le_antisymm (by simpa using Y.rank_le_card_height) hl
  obtain ⟨J,-,hj⟩ := (rank_iff_ordered_minor _).mp hr
  exact ⟨J,hj⟩

theorem IntegralSet.move {W : Set CFrame} (hi : IntegralSet W) {B : BasisMatrix} (h : B.det ≠ 0) :
    IntegralSet (move B W) := by
  obtain ⟨Y,hy,hr⟩ := hi.nonempty
  refine ⟨⟨_,⟨Y,hy,rfl⟩,full_mul (Y := Y) hr h⟩, ?_⟩
  intro m n F G hf hg hv
  rw [vanishes_move,map_mul] at hv
  rw [vanishes_move,vanishes_move]
  exact hi.prime (homogeneous_pull hf B) (homogeneous_pull hg B) hv

end Boundary.Pivot.Plucker
