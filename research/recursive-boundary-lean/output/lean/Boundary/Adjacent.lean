import Boundary.Source

/-! # Monotonicity of maximal minors under an adjacent column addition

This uses multilinearity in one column of the selected minor, so it only requires
nonnegativity of the ordered maximal minors of the original rectangular matrix.
-/

noncomputable section

namespace Boundary

variable {k n : ℕ} {C : Mat k n ℝ} {s d : Fin n} {r : ℝ}

@[simp] theorem addColumn_apply (C : Mat k n ℝ) (s d : Fin n) (r : ℝ)
    (i : Fin k) (j : Fin n) :
    addColumn C s d r i j = if j = d then C i d + r * C i s else C i j := by
  simp only [addColumn, Matrix.updateCol_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

@[simp] theorem addColumn_zero (C : Mat k n ℝ) (s d : Fin n) :
    addColumn C s d 0 = C := by
  simp [addColumn]

theorem addColumn_minor_of_not_mem (C : Mat k n ℝ) (s d : Fin n) (r : ℝ)
    {T : Fin k → Fin n} (hd : ∀ j, T j ≠ d) :
    ((addColumn C s d r).submatrix id T).det = (C.submatrix id T).det := by
  congr 1
  ext i j
  simp [hd j]

/-- Exact change of a minor containing the receiving column. This formula is
valid even when the updated index list has a repetition. -/
theorem addColumn_minor (C : Mat k n ℝ) (s : Fin n) (r : ℝ)
    {T : Fin k → Fin n} (hT : Function.Injective T) (i : Fin k) :
    ((addColumn C s (T i) r).submatrix id T).det =
      (C.submatrix id T).det + r * (C.submatrix id (Function.update T i s)).det := by
  have h₁ : (addColumn C s (T i) r).submatrix id T =
      (C.submatrix id T).updateCol i
        ((fun j => (C.submatrix id T) j i) + r • (fun j => C j s)) := by
    ext j l
    simp only [Matrix.submatrix_apply, id_eq, addColumn_apply, hT.eq_iff,
      Matrix.updateCol_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h₂ : (C.submatrix id T).updateCol i (fun j => C j s) =
      C.submatrix id (Function.update T i s) := by
    ext j l
    by_cases e : l = i <;> simp [e]
  rw [h₁, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, h₂]

/-- Moving one selected index by a single step cannot reverse any strict
inequality. When strict monotonicity fails, two columns coincide. -/
theorem monotone_update_adjacent {T : Fin k → Fin n} (hT : StrictMono T)
    (i : Fin k) (hadj : s.val + 1 = (T i).val ∨ (T i).val + 1 = s.val) :
    Monotone (Function.update T i s) := by
  refine monotone_iff_forall_lt.mpr ?_
  intro j l hjl
  have h := hT hjl
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, Function.update_of_ne hjl.ne']
    omega
  by_cases hl : l = i
  · subst l
    rw [Function.update_of_ne hj, Function.update_self]
    omega
  rw [Function.update_of_ne hj, Function.update_of_ne hl]
  exact h.le

/-- Extending ordered nonnegativity to weakly ordered lists. -/
theorem Nonnegative.monotone_minor (hC : Nonnegative C)
    {T : Fin k → Fin n} (hT : Monotone T) : 0 ≤ (C.submatrix id T).det := by
  by_cases hi : Function.Injective T
  · exact hC T (hT.strictMono_of_injective hi)
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hi
  rw [Matrix.det_zero_of_column_eq hn (by intro l; simp [he])]

/-- All ordered maximal minors are weakly increasing under an adjacent addition. -/
theorem minor_le_addColumn (hC : Nonnegative C)
    (hadj : s.val + 1 = d.val ∨ d.val + 1 = s.val) (hr : 0 ≤ r)
    {T : Fin k → Fin n} (hT : StrictMono T) :
    (C.submatrix id T).det ≤ ((addColumn C s d r).submatrix id T).det := by
  by_cases hd : ∃ i, T i = d
  · obtain ⟨i, rfl⟩ := hd
    rw [addColumn_minor C s r hT.injective i]
    exact le_add_of_nonneg_right (mul_nonneg hr
      (hC.monotone_minor (monotone_update_adjacent hT i hadj)))
  exact le_of_eq (addColumn_minor_of_not_mem C s d r (not_exists.mp hd)).symm

theorem Nonnegative.addColumn (hC : Nonnegative C)
    (hadj : s.val + 1 = d.val ∨ d.val + 1 = s.val) (hr : 0 ≤ r) :
    Nonnegative (Boundary.addColumn C s d r) :=
  fun T hT => (hC T hT).trans (minor_le_addColumn hC hadj hr hT)

theorem SourceFrame.addColumn (hC : SourceFrame C)
    (hadj : s.val + 1 = d.val ∨ d.val + 1 = s.val) (hr : 0 ≤ r) :
    SourceFrame (Boundary.addColumn C s d r) := by
  obtain ⟨hn, T, hT, hp⟩ := hC
  exact ⟨hn.addColumn hadj hr, T, hT, hp.trans_le (minor_le_addColumn hn hadj hr hT)⟩

end Boundary
