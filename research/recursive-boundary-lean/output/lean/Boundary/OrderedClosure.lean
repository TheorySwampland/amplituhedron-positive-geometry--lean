import Boundary.AllLabels

/-!
# Homogeneous closure with the usual increasing Plücker coordinates

A polynomial in all alternating coordinates can be replaced, preserving
its degree and evaluation on every frame, by one in the increasing
coordinates. Conversely a polynomial in the increasing labels is pulled
back by the inclusion of labels.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open MvPolynomial Set Matrix

attribute [local irreducible] Matrix.det

def orderedDelta (Y : CFrame) : Ordered → ℂ := fun i => delta Y i.val

theorem label_polynomial (I : Label) :
    ∃ p : MvPolynomial Ordered ℂ, p.IsHomogeneous 1 ∧
      ∀ Y : CFrame, eval (orderedDelta Y) p = delta Y I := by
  by_cases hi : Function.Injective I
  · obtain ⟨J,e,rfl⟩ := strict_sort I hi
    refine ⟨C ((Equiv.Perm.sign e : ℤ) : ℂ) * X J,isHomogeneous_C_mul_X _ _,?_⟩
    intro Y
    rw [map_mul,eval_C,eval_X]
    exact (Matrix.det_permute' e (Y.submatrix id J.val)).symm
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
    refine ⟨0,isHomogeneous_zero _ _ 1,?_⟩
    intro Y
    rw [map_zero]
    exact (Matrix.det_zero_of_column_eq (M := Y.submatrix id I) hne (by intro k; simp [hij])).symm

theorem ordered_polynomial {d : ℕ} {F : HPoly} (hf : F.IsHomogeneous d) :
    ∃ p : MvPolynomial Ordered ℂ, p.IsHomogeneous d ∧
      ∀ Y : CFrame, eval (orderedDelta Y) p = eval (delta Y) F := by
  choose a ha he using label_polynomial
  refine ⟨aeval a F,by simpa only [one_mul] using hf.aeval a ha,?_⟩
  intro Y
  have hv : (fun i => aeval (orderedDelta Y) (a i)) = delta Y :=
    funext fun i => he i Y
  exact (comp_aeval_apply a (aeval (orderedDelta Y)) F).trans
    (congrArg (fun v => aeval v F) hv)

def orderedClosure (S : Set CFrame) : Set CFrame :=
  {Y | ∀ d : ℕ, ∀ p : MvPolynomial Ordered ℂ, p.IsHomogeneous d →
    (∀ A ∈ S, eval (orderedDelta A) p = 0) → eval (orderedDelta Y) p = 0}

theorem projClosure_eq_ordered (S : Set CFrame) :
    projClosure S = orderedClosure S := by
  ext Y
  constructor
  · intro hy d p hp hv
    have he (A : CFrame) : eval (delta A) (rename Subtype.val p) = eval (orderedDelta A) p :=
      eval_rename _ _ _
    rw [← he]
    exact hy d _ hp.rename_isHomogeneous fun A h => (he A).trans (hv A h)
  · intro hy d F hf hv
    obtain ⟨p,hp,he⟩ := ordered_polynomial hf
    rw [← he]
    exact hy d p hp fun A h => (he A).trans (hv A h)

theorem ProjectivePoint.basic_ordered {V : Set CFrame} {d : ℕ} {F : HPoly}
    (hf : F.IsHomogeneous d) :
    ∃ p : MvPolynomial Ordered ℂ, p.IsHomogeneous d ∧
      ProjectivePoint.basic V F = ProjectivePoint.basic V (rename Subtype.val p) := by
  obtain ⟨p,hp,he⟩ := ordered_polynomial hf
  refine ⟨p,hp,?_⟩
  ext x
  obtain ⟨Y,_,_,hy⟩ := x.represented
  rw [ProjectivePoint.mem_basic_iff hy hf,ProjectivePoint.mem_basic_iff hy hp.rename_isHomogeneous,
    eval_rename,← he]
  rfl

end Boundary.Pivot.Plucker
