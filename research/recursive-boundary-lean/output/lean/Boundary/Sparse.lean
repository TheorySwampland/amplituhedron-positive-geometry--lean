import Boundary.Adjacent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Maximal minors of the strict four-wall family

The calculation has fifteen possible ordered minors in the six-column core.
After replacing each leaf by two positive multiples, the sign is unchanged
unless two selected columns come from the same leaf, in which case it vanishes.
-/

noncomputable section

namespace Boundary

variable {a b x : Fin 4 → ℝ}

/-- The three-row minor remaining after Laplace expansion in the first row. -/
def sourceLap (M : Mat 4 4 ℝ) (i j k : Fin 4) : ℝ :=
  M 1 i * M 2 j * M 3 k - M 1 i * M 2 k * M 3 j
  - M 1 j * M 2 i * M 3 k + M 1 j * M 2 k * M 3 i
  + M 1 k * M 2 i * M 3 j - M 1 k * M 2 j * M 3 i

theorem sourceDet4 (M : Mat 4 4 ℝ) :
    M.det = (-1 : ℝ) ^ 0 * M 0 0 * sourceLap M 1 2 3 + (-1 : ℝ) ^ 1 * M 0 1 * sourceLap M 0 2 3 +
      (-1 : ℝ) ^ 2 * M 0 2 * sourceLap M 0 1 3 + (-1 : ℝ) ^ 3 * M 0 3 * sourceLap M 0 1 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  rfl

set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem index_cases : ∀ i j k l : Fin 6, i < j → j < k → k < l →
    (i,j,k,l) = (0,1,2,3) ∨ (i,j,k,l) = (0,1,2,4) ∨ (i,j,k,l) = (0,1,2,5) ∨
    (i,j,k,l) = (0,1,3,4) ∨ (i,j,k,l) = (0,1,3,5) ∨ (i,j,k,l) = (0,1,4,5) ∨
    (i,j,k,l) = (0,2,3,4) ∨ (i,j,k,l) = (0,2,3,5) ∨ (i,j,k,l) = (0,2,4,5) ∨
    (i,j,k,l) = (0,3,4,5) ∨ (i,j,k,l) = (1,2,3,4) ∨ (i,j,k,l) = (1,2,3,5) ∨
    (i,j,k,l) = (1,2,4,5) ∨ (i,j,k,l) = (1,3,4,5) ∨ (i,j,k,l) = (2,3,4,5) := by
  decide

set_option maxHeartbeats 3000000 in
private theorem core_minor_aux (h : StrictCore a b x) (i j k l : Fin 6)
    (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) :
    0 < ((core a b).submatrix id ![i,j,k,l]).det := by
  rw [sourceDet4]
  rcases index_cases i j k l h₁ h₂ h₃ with
    e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  all_goals
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    norm_num [sourceLap, core]
  · convert sub_pos.mp (h.hcross 2 3 (by decide)) using 1 <;> ring
  · convert sub_pos.mp (h.hcross 1 3 (by decide)) using 1 <;> ring
  · convert sub_pos.mp (h.hcross 1 2 (by decide)) using 1 <;> ring
  · convert sub_pos.mp (h.hcross 0 3 (by decide)) using 1 <;> ring
  · convert sub_pos.mp (h.hcross 0 2 (by decide)) using 1 <;> ring
  · convert sub_pos.mp (h.hcross 0 1 (by decide)) using 1 <;> ring
  · convert h.ha 3 using 1 <;> ring
  · convert h.ha 2 using 1 <;> ring
  · convert h.ha 1 using 1 <;> ring
  · convert h.ha 0 using 1 <;> ring
  · convert h.hb 3 using 1 <;> ring
  · convert h.hb 2 using 1 <;> ring
  · convert h.hb 1 using 1 <;> ring
  · convert h.hb 0 using 1 <;> ring

/-- All fifteen ordered four-minors of the compressed core are strictly positive. -/
theorem core_minor_pos (h : StrictCore a b x) {T : Fin 4 → Fin 6} (hT : StrictMono T) :
    0 < ((core a b).submatrix id T).det := by
  have e : T = ![T 0, T 1, T 2, T 3] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact core_minor_aux h _ _ _ _ (hT (a := 0) (b := 1) (by decide))
    (hT (a := 1) (b := 2) (by decide)) (hT (a := 2) (b := 3) (by decide))

theorem monotone_slot : Monotone slot := by
  exact fun i j hij => (by decide : ∀ i j : Fin 10, i ≤ j → slot i ≤ slot j) i j hij

theorem leafWeight_pos (h : ∀ i, 0 < x i) (j : Fin 10) : 0 < leafWeight x j := by
  fin_cases j <;> simp [leafWeight, h]

theorem sparse_minor (a b x : Fin 4 → ℝ) (T : Fin 4 → Fin 10) :
    ((sparse a b x).submatrix id T).det =
      (∏ i, leafWeight x (T i)) * ((core a b).submatrix id (slot ∘ T)).det := by
  rw [← Matrix.det_mul_row (fun j => leafWeight x (T j)) ((core a b).submatrix id (slot ∘ T))]
  congr 1
  ext i j
  simp [sparse, mul_comm]

theorem sparse_minor_pos (h : StrictCore a b x) {T : Fin 4 → Fin 10}
    (hT : StrictMono (slot ∘ T)) : 0 < ((sparse a b x).submatrix id T).det := by
  rw [sparse_minor]
  exact mul_pos (Finset.prod_pos fun _ _ => leafWeight_pos h.hx _) (core_minor_pos h hT)

theorem sparse_minor_zero {a b x : Fin 4 → ℝ} {T : Fin 4 → Fin 10}
    (hT : ¬ Function.Injective (slot ∘ T)) : ((sparse a b x).submatrix id T).det = 0 := by
  rw [sparse_minor]
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hT
  rw [Matrix.det_zero_of_column_eq hn (by intro l; exact congrArg (core a b l) he), mul_zero]

theorem sparse_nonnegative (h : StrictCore a b x) : Nonnegative (sparse a b x) := by
  intro T hT
  by_cases e : Function.Injective (slot ∘ T)
  · exact (sparse_minor_pos h ((monotone_slot.comp hT.monotone).strictMono_of_injective e)).le
  · exact le_of_eq (sparse_minor_zero e).symm

theorem denomCols_strictMono : StrictMono denomCols := by
  unfold StrictMono
  decide

theorem sparse_denom_pos (h : StrictCore a b x) : 0 < ((sparse a b x).submatrix id denomCols).det :=
  sparse_minor_pos h (by unfold StrictMono; decide)

theorem sparse_sourceFrame (h : StrictCore a b x) : SourceFrame (sparse a b x) :=
  ⟨sparse_nonnegative h, denomCols, denomCols_strictMono, sparse_denom_pos h⟩

end Boundary
