import Boundary.Rational

/-! # Finite sign descriptions under rational changes of coordinates -/

noncomputable section

namespace Boundary.Affine

open MvPolynomial

variable {ι κ : Type} {S : Set (Point ι)} {U : Set (Point κ)}

/-- The product of numerator and denominator has the same sign as the fraction
even when the denominator changes sign across the chart. -/
theorem RatOn.sign_equation {f : Point ι → ℝ} (hf : RatOn S f) :
    ∃ r : MvPolynomial ι ℝ, ∀ x ∈ S,
      (0 < eval x r ↔ 0 < f x) ∧ (eval x r < 0 ↔ f x < 0) := by
  obtain ⟨p, q, h⟩ := hf
  refine ⟨p * q, fun x hx => ?_⟩
  obtain ⟨hq, hf⟩ := h x hx
  have he : eval x (p * q) = f x * (eval x q) ^ 2 := by
    rw [map_mul, hf, sq, ← mul_assoc, div_mul_cancel₀ _ hq]
  rw [he]
  have hp := sq_pos_of_ne_zero hq
  refine ⟨mul_pos_iff_of_pos_right hp, ?_⟩
  simpa only [zero_mul] using mul_lt_mul_iff_left₀ (b := f x) (c := 0) hp

/-- Pull back a finite sign description without requiring a common denominator
or a fixed sign of individual denominators. -/
theorem FiniteSigns.preimage_inter {F : Point ι → Point κ} (hU : FiniteSigns U)
    (hS : FiniteSigns S) (hF : ∀ i, RatOn S (fun x => F x i)) :
    FiniteSigns (S ∩ F ⁻¹' U) := by
  classical
  obtain ⟨A, hA⟩ := hS
  obtain ⟨B, hB⟩ := hU
  choose p hp using fun q : MvPolynomial κ ℝ => (RatOn.eval_comp hF q).sign_equation
  refine ⟨A ∪ B.image p, fun x y hxy => ?_⟩
  have he := hA x y fun q hq => hxy q (Finset.mem_union_left _ hq)
  by_cases hx : x ∈ S
  · have hy := he.mp hx
    refine and_congr he (hB (F x) (F y) fun q hq => ?_)
    obtain ⟨h₁, h₂⟩ := hxy (p q) (Finset.mem_union_right _ (Finset.mem_image_of_mem p hq))
    exact ⟨(hp q x hx).1.symm.trans (h₁.trans (hp q y hy).1),
      (hp q x hx).2.symm.trans (h₂.trans (hp q y hy).2)⟩
  · have hy := mt he.mpr hx
    simp [hx, hy]

end Boundary.Affine
