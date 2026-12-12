import Boundary.TreeMap

/-!
# Closed sign conditions on source representatives

A full frame represents a nonnegative plane exactly when it, or the frame
obtained by interchanging the first two rows, has nonnegative ordered minors.
This statement also holds without the full-rank condition.
-/

noncomputable section

namespace Boundary.Pivot

open Set Matrix

attribute [local irreducible] Matrix.det

def reverseRows (A : Source) : Source :=
  A.submatrix (Equiv.swap 0 1) id

theorem reverseRows_span (A : Source) : rowSpace (reverseRows A) = rowSpace A := by
  have h : (reverseRows A).row = A.row ∘ Equiv.swap 0 1 := rfl
  rw [rowSpace,rowSpace,h,(Equiv.swap (0 : Fin 4) 1).surjective.range_comp]

theorem reverseRows_det (A : Source) (t : Fin 4 → Fin 10) :
    ((reverseRows A).submatrix id t).det = -(A.submatrix id t).det := by
  change ((A.submatrix id t).submatrix (Equiv.swap 0 1) id).det = _
  rw [Matrix.det_permute,Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  simp

theorem nonnegative_representative (A : Source) :
    (∃ C : Source, Nonnegative C ∧ rowSpace C = rowSpace A) ↔
      Nonnegative A ∨ Nonnegative (reverseRows A) := by
  constructor
  · rintro ⟨C,hc,he⟩
    obtain ⟨U,hu⟩ := rowSpace_le_iff.mp he.ge
    have hd (s : Fin 4 → Fin 10) :
        (A.submatrix id s).det = U.det * (C.submatrix id s).det := by
      rw [← hu]
      exact Matrix.det_mul U (C.submatrix id s)
    rcases le_total 0 U.det with hp|hn
    · exact Or.inl fun s hs => (hd s).symm ▸ mul_nonneg hp (hc s hs)
    · right
      intro s hs
      rw [reverseRows_det,hd]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hn (hc s hs))
  · rintro (h|h)
    · exact ⟨A,h,rfl⟩
    · exact ⟨reverseRows A,h,reverseRows_span _⟩

theorem nonnegative_closed : IsClosed {A : Source | Nonnegative A} := by
  unfold Nonnegative
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_id.matrix_submatrix id s).matrix_det

theorem representative_closed :
    IsClosed {A : Source | ∃ C : Source, Nonnegative C ∧ rowSpace C = rowSpace A} := by
  have h : Continuous reverseRows := continuous_id.matrix_submatrix (Equiv.swap 0 1) id
  have he : {A : Source | ∃ C : Source, Nonnegative C ∧ rowSpace C = rowSpace A} =
      {A : Source | Nonnegative A} ∪ reverseRows ⁻¹' {A : Source | Nonnegative A} :=
    Set.ext nonnegative_representative
  rw [he]
  exact nonnegative_closed.union (nonnegative_closed.preimage h)

end Boundary.Pivot
