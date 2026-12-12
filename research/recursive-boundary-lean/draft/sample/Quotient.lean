import Boundary.Normalize
import Mathlib.Order.Fin.Tuple

/-! # Ordered positivity of the projected leaf configuration -/

noncomputable section

namespace Boundary

open Matrix

private def addFirst {k n : ℕ} (s : Fin k → Fin n) : Fin (k+1) → Fin (n+1) :=
  Fin.cons (α := fun _ => Fin (n+1)) 0 (fun i => (s i).succ)

private theorem strict_addFirst {k n : ℕ} {s : Fin k → Fin n} (hs : StrictMono s) :
    StrictMono (addFirst s) :=
  (Fin.strictMono_cons (a := 0) (f := fun i => (s i).succ)).mpr
    ⟨fun i => Fin.succ_pos _, fun _ _ h => Fin.succ_lt_succ_iff.mpr (hs h)⟩

private theorem first_eq_one {n : ℕ} (A : Mat (n+1) (n+1) ℝ)
    (h : ∀ j, A 0 j = if 0 = j then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fintype.sum_eq_single 0]
  · simp [h]
  · intro i hi
    simp [h, hi.symm]

/-- Deleting a leading standard row and its pivot column preserves positivity. -/
private theorem positive_of_first_column {k n : ℕ} (Z : Mat (n+1) (k+1) ℝ)
    (hz : Positive Z) (he : ∀ j, Z 0 j = if 0 = j then 1 else 0) :
    Positive (Z.submatrix Fin.succ Fin.succ) := by
  intro s hs
  have hp := hz (addFirst s) (strict_addFirst hs)
  rw [first_eq_one (Z.submatrix (addFirst s) id)
    (by intro j; simpa [addFirst] using he j)] at hp
  simpa only [Matrix.submatrix_submatrix, Function.comp_def, addFirst, Fin.cons_succ, id_eq] using hp

theorem normalized_head_entry {n : ℕ} {Z : Mat (n+2) n ℝ}
    (hz : Positive Z) (i j : Fin n) :
    normalized Z i.castSucc.castSucc j = if i = j then 1 else 0 := by
  change headBlock (normalized Z) i j = _
  rw [headBlock_normalized hz, Matrix.one_apply]

/-- For the normalized basis, the quotient by the central pair has all
ordered leaf minors positive. -/
theorem quotient_positive_aux {n : ℕ} {Z : Mat (n+2+2) (n+2) ℝ} (hz : Positive Z) :
    Positive ((normalized Z).submatrix
      (fun i : Fin (n+2) => i.succ.succ) (fun i : Fin n => i.succ.succ)) := by
  have h := positive_of_first_column (normalized Z) (normalized_positive hz)
    (normalized_head_entry hz 0)
  exact positive_of_first_column _ h (fun j => by simpa using
    normalized_head_entry hz (0 : Fin (n+1)).succ j.succ)

end Boundary
