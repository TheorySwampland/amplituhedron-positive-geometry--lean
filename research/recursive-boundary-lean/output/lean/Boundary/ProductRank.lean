import Boundary.ExtendFrame

/-!
# Positive external data preserve every nonnegative source plane

Enlarge a nonnegative frame to the output row count by repeated coordinate
extensions. The square product has positive determinant by Cauchy–Binet.
Surjectivity onto the original coordinates follows by dropping the new rows.
There is no positivity hypothesis on smaller minors.
-/

noncomputable section

namespace Boundary

open Finset Matrix OAI.Problem336.CauchyBinet

attribute [local irreducible] Matrix.det

variable {k n m : ℕ}

/-- Reindex the reversed principal minor on any ordered set of columns. -/
theorem square_product_term (C : Mat k n ℝ) (Z : Mat n k ℝ)
    {s : Finset (Fin n)} (hs : s.card = k) :
    ((Z * C).submatrix (Subtype.val : s → Fin n) Subtype.val).det =
      (Z.submatrix (s.orderEmbOfFin hs) id).det * (C.submatrix id (s.orderEmbOfFin hs)).det := by
  let e := (s.orderIsoOfFin hs).toEquiv
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.det_mul]
  exact congrArg Matrix.det (Matrix.submatrix_mul Z C (s.orderEmbOfFin hs) id
    (s.orderEmbOfFin hs) Function.bijective_id)

theorem square_product_pos {C : Mat k n ℝ} {Z : Mat n k ℝ}
    (hc : SourceFrame C) (hz : Positive Z) : 0 < (C * Z).det := by
  classical
  rw [det_mul_eq_sum_principal_minors,Fintype.card_fin]
  apply Finset.sum_pos'
  · intro s hs
    have he := (Finset.mem_powersetCard.mp hs).2
    rw [square_product_term _ _ he]
    exact mul_nonneg (hz _ (s.orderEmbOfFin he).strictMono).le
      (hc.1 _ (s.orderEmbOfFin he).strictMono)
  · obtain ⟨t,ht,hp⟩ := hc.2
    let F := Finset.univ.image t
    have hF : F.card = k := by
      rw [Finset.card_image_of_injective _ ht.injective, Finset.card_univ,Fintype.card_fin]
    have he := Finset.orderEmbOfFin_unique hF
      (fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)) ht
    refine ⟨F,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hF⟩,?_⟩
    rw [square_product_term _ _ hF, ← he]
    exact mul_pos (hz t ht) hp

theorem drop_first_surjective {C : Mat k n ℝ} {Z : Mat n m ℝ} {d : Fin n}
    (h : Function.Surjective (prepend C d * Z).mulVec) :
    Function.Surjective (C * Z).mulVec := by
  intro v
  obtain ⟨w,hw⟩ := h (Fin.cons (α := fun _ => ℝ) 0 v)
  exact ⟨w,funext fun i => congrFun hw i.succ⟩

/-- The amplituhedron map lands on k-planes on the whole source, even on
faces of arbitrary codimension. -/
theorem product_full_rank {C : Mat k n ℝ} {Z : Mat n m ℝ} (hkm : k ≤ m)
    (hmn : m ≤ n) (hc : SourceFrame C) (hz : Positive Z) : (C * Z).rank = k := by
  induction hkm using Nat.decreasingInduction with
  | self =>
    rw [Matrix.rank_of_det_ne_zero (square_product_pos hc hz).ne',Fintype.card_fin]
  | of_succ k hkm ih =>
    obtain ⟨d,hd⟩ := extend_frame hc (hkm.trans_le hmn)
    have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      ((ih hd).trans (Fintype.card_fin _).symm)
    exact (Matrix.mulVec_surjective_iff_rank_eq_card.mp (drop_first_surjective hs)).trans
      (Fintype.card_fin _)

theorem product_plane {C : Mat k n ℝ} {Z : Mat n m ℝ} (hkm : k ≤ m)
    (hmn : m ≤ n) (hc : Nonnegative C) (hr : Module.finrank ℝ (spanRows C) = k)
    (hz : Positive Z) : Module.finrank ℝ (spanRows (C * Z)) = k := by
  rw [spanRows,Matrix.finrank_span_range_row]
  exact product_full_rank hkm hmn ((sourceFrame_iff_finrank C).mpr ⟨hc,hr⟩) hz

end Boundary
