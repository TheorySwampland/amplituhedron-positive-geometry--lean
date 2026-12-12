import Boundary.Sparse

/-! # The four wall openings

For an arbitrary signed opening vector the four witness minors are exactly the
displayed monomials, including their coefficients. For a nonnegative opening
vector every ordered maximal minor stays nonnegative.
-/

noncomputable section

namespace Boundary

variable {a b x t : Fin 4 → ℝ}

theorem openSource_zero (a b x : Fin 4 → ℝ) : openSource a b x 0 = sparse a b x := by
  simp [openSource]

/-- The explicit row formula records the cross terms of two successive
operations in opposite directions on each pair of adjacent columns. -/
theorem openSource_row (a b x t : Fin 4 → ℝ) (i : Fin 4) :
    openSource a b x t i =
      ![core a b i 0, core a b i 1, core a b i 2,
        core a b i 2 * x 0 + t 1 * (core a b i 3 + t 0 * (core a b i 2 * x 0)),
        core a b i 3 + t 0 * (core a b i 2 * x 0), core a b i 3 * x 1,
        core a b i 4,
        core a b i 4 * x 2 + t 3 * (core a b i 5 + t 2 * (core a b i 4 * x 2)),
        core a b i 5 + t 2 * (core a b i 4 * x 2), core a b i 5 * x 3] := by
  funext j
  fin_cases j <;> norm_num [openSource, sparse, slot, leafWeight]

/-- When opening `i` is closed, row `i` is supported on the central pair and
its own leaf, regardless of the other three openings. -/
theorem openSource_support (a b x : Fin 4 → ℝ) {t : Fin 4 → ℝ}
    {i : Fin 4} (hi : t i = 0) {j : Fin 10}
    (h₀ : j ≠ 0) (h₁ : j ≠ 1) (h₂ : j.val ≠ 2 * i.val + 2)
    (h₃ : j.val ≠ 2 * i.val + 3) : openSource a b x t i j = 0 := by
  rw [openSource_row]
  fin_cases i <;> fin_cases j <;> first
    | exact (h₀ rfl).elim
    | exact (h₁ rfl).elim
    | exact (h₂ rfl).elim
    | exact (h₃ rfl).elim
    | norm_num [core] <;> first | exact hi | exact Or.inl hi

theorem openSource_sourceFrame (h : StrictCore a b x) (ht : ∀ i, 0 ≤ t i) :
    SourceFrame (openSource a b x t) := by
  unfold openSource
  apply SourceFrame.addColumn _ (by decide) (ht 3)
  apply SourceFrame.addColumn _ (by decide) (ht 2)
  apply SourceFrame.addColumn _ (by decide) (ht 1)
  exact (sparse_sourceFrame h).addColumn (by decide) (ht 0)

theorem openSource_nonnegative (h : StrictCore a b x) (ht : ∀ i, 0 ≤ t i) :
    Nonnegative (openSource a b x t) := (openSource_sourceFrame h ht).1

/-- The denominator witness does not change at any of the four moves. -/
theorem openSource_denom (a b x t : Fin 4 → ℝ) :
    ((openSource a b x t).submatrix id denomCols).det = b 0 * a 1 - a 0 * b 1 := by
  rw [sourceDet4]
  simp only [sourceLap, Matrix.submatrix_apply, id_eq, openSource_row]
  norm_num [core, denomCols]
  ring

theorem openSource_denom_pos (h : StrictCore a b x) (t : Fin 4 → ℝ) :
    0 < ((openSource a b x t).submatrix id denomCols).det := by
  rw [openSource_denom]
  exact h.hcross 0 1 (by decide)

def witnessCoeff (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0 * x 1, 1, x 2 * x 3, 1]

theorem witnessCoeff_pos (hx : ∀ i, 0 < x i) (i : Fin 4) : 0 < witnessCoeff x i := by
  fin_cases i <;> simp [witnessCoeff, mul_pos (hx 0) (hx 1), mul_pos (hx 2) (hx 3)]

theorem witnessCols_strictMono (i : Fin 4) : StrictMono (witnessCols i) := by
  fin_cases i <;> decide

set_option maxHeartbeats 1000000 in
theorem openSource_witness (a b x t : Fin 4 → ℝ) (i : Fin 4) :
    ((openSource a b x t).submatrix id (witnessCols i)).det = t i * witnessCoeff x i := by
  rw [sourceDet4]
  simp only [sourceLap, Matrix.submatrix_apply, id_eq, openSource_row]
  fin_cases i <;> norm_num [core, witnessCols, witnessCoeff] <;> ring

theorem openSource_witness_pos (h : StrictCore a b x) (i : Fin 4) (hi : 0 < t i) :
    0 < ((openSource a b x t).submatrix id (witnessCols i)).det := by
  rw [openSource_witness]
  exact mul_pos hi (witnessCoeff_pos h.hx i)

end Boundary
