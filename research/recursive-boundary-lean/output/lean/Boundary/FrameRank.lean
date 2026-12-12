import Boundary.CauchyBinet
import Boundary.Necessary
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Sort

/-!
# Ordered source minors and the rank of the source plane

A full row rank matrix has a right inverse. Expanding the determinant of
the resulting identity by Cauchy–Binet detects an invertible set of
columns, which we read in increasing order. This works in every size.
-/

noncomputable section

namespace Boundary

open Matrix Finset
open OAI.Problem336.CauchyBinet

variable {k n : ℕ}

theorem rank_iff_ordered_minor {K : Type} [Field K] (A : Mat k n K) :
    A.rank = k ↔ ∃ s : Fin k → Fin n, StrictMono s ∧ (A.submatrix id s).det ≠ 0 := by
  constructor
  · intro hr
    have hs : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hr.trans (Fintype.card_fin k).symm)
    obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
    have hd : (A * B).det ≠ 0 := by rw [hB, Matrix.det_one]; exact one_ne_zero
    rw [det_mul_eq_sum_principal_minors, Fintype.card_fin] at hd
    obtain ⟨s,hsk,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hk := (mem_powersetCard.mp hsk).2
    let e := (s.orderIsoOfFin hk).toEquiv
    let i : Fin k → Fin n := fun j => (e j).val
    have he : ((B * A).submatrix (Subtype.val : s → Fin n) Subtype.val).det =
        (B.submatrix i id).det * (A.submatrix id i).det := by
      rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.det_mul]
      exact congrArg Matrix.det (Matrix.submatrix_mul B A i id i Function.bijective_id)
    rw [he] at hn
    exact ⟨i, (s.orderEmbOfFin hk).strictMono, (mul_ne_zero_iff.mp hn).2⟩
  · rintro ⟨s, -, hs⟩
    have h := A.rank_submatrix_le id s
    rw [Matrix.rank_of_det_ne_zero hs, Fintype.card_fin] at h
    exact le_antisymm (by simpa using A.rank_le_card_height) h

/-- The positive-minor witness in the chart test is exactly the requirement
that the nonnegative representative span a k-plane. -/
theorem sourceFrame_iff_rank (A : Mat k n ℝ) :
    SourceFrame A ↔ Nonnegative A ∧ A.rank = k := by
  rw [rank_iff_ordered_minor]
  constructor
  · rintro ⟨h,s,hs,hd⟩
    exact ⟨h,s,hs,hd.ne'⟩
  · rintro ⟨h,s,hs,hd⟩
    exact ⟨h,s,hs,lt_of_le_of_ne (h s hs) hd.symm⟩

theorem sourceFrame_iff_finrank (A : Mat k n ℝ) :
    SourceFrame A ↔ Nonnegative A ∧ Module.finrank ℝ (spanRows A) = k := by
  rw [sourceFrame_iff_rank, spanRows, Matrix.finrank_span_range_row]

/-- The full quantified image with rank measured intrinsically in the
source row space. No restriction on the target chart is used here. -/
theorem chartImage_iff_finrank (Z : Mat n (k + 4) ℝ) (B : Mat (k + 4) (k + 4) ℝ)
    (e : Positions k) (x : Affine.Point (Index k)) :
    x ∈ chartImage Z B e ↔ ∃ A : Mat k n ℝ, Nonnegative A ∧
      Module.finrank ℝ (spanRows A) = k ∧
      spanRows (A * Z) = spanRows (graphFrameIn e x * B) := by
  simp only [chartImage, Set.mem_setOf_eq, sourceFrame_iff_finrank, and_assoc]

end Boundary
