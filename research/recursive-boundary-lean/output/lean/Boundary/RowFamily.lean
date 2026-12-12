import Boundary.Inverse
import Boundary.PivotTest
import Boundary.Parameter
import Boundary.RowPositive

/-!
# The actual external rows defining the graph map

Each coefficient belongs to exactly one row in the independent source frame.
The two neighboring pairs of leaves produce just two distinct systems to
invert, with external labels 1245 and 1289.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix

attribute [local irreducible] Matrix.det Matrix.inv Positive

def baseLabels : Fin 4 → Fin 10 := ![2, 5, 6, 9]

def rowLabels : Fin 4 → Fin 4 → Fin 10 :=
  ![![0, 1, 3, 4], ![0, 1, 3, 4], ![0, 1, 7, 8], ![0, 1, 7, 8]]

/-- The family of frames `rowSource u * Z` in the fixed pivot and free columns. -/
def rowFamily (Z : Data) : Family where
  bP := piv (Z.submatrix baseLabels id)
  bF := free (Z.submatrix baseLabels id)
  LP i := piv (Z.submatrix (rowLabels i) id)
  LF i := free (Z.submatrix (rowLabels i) id)

theorem rowSource_eval (Z : Data) (u : Chart) (i : Fin 4) (j : Fin 8) :
    (rowSource u * Z) i j =
      Z (baseLabels i) j + ∑ k : Fin 4, u i k * Z (rowLabels i k) j := by
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, rowSource, rowLabels, baseLabels] <;> ring

theorem rowFamily_P (Z : Data) (u : Chart) :
    (rowFamily Z).P u = piv (rowSource u * Z) := by
  ext i j
  rw [Family.P_row, Pi.add_apply, vecMul_apply_eq_sum]
  simp only [rowFamily, piv, submatrix_apply, id_eq]
  exact (rowSource_eval Z u i (pcols j)).symm

theorem rowFamily_F (Z : Data) (u : Chart) :
    (rowFamily Z).F u = free (rowSource u * Z) := by
  ext i j
  rw [Family.F_row, Pi.add_apply, vecMul_apply_eq_sum]
  simp only [rowFamily, free, submatrix_apply, id_eq]
  exact (rowSource_eval Z u i (fcols j)).symm

theorem rowFamily_forward (Z : Data) (u : Chart) :
    (rowFamily Z).forward u = coord (rowSource u * Z) := by
  rw [Family.forward, rowFamily_P, rowFamily_F, coord]

/-- The inverse domain can be tested by ordinary stacked determinants. -/
theorem rowFamily_good_iff (Z : Data) (u : Chart) :
    (rowFamily Z).Good u ↔ (piv (rowSource u * Z)).det ≠ 0 ∧
      ∀ i, bracket (rowSource u * Z) Z (rowLabels i) ≠ 0 := by
  rw [Family.Good, rowFamily_P, rowFamily_forward]
  refine and_congr_right fun hp => forall_congr' fun i => ?_
  exact (det_stack_pivot_ne_iff _ (Z.submatrix (rowLabels i) id) hp).symm

theorem rowFamily_good_of_brackets {Z : Data} {u : Chart}
    (h : Z.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1)
    (hd : bracket (rowSource u * Z) Z ![2, 3, 4, 5] ≠ 0)
    (hL : ∀ i, bracket (rowSource u * Z) Z (rowLabels i) ≠ 0) :
    (rowFamily Z).Good u := by
  rw [bracket_denominator _ h] at hd
  exact (rowFamily_good_iff Z u).mpr ⟨hd, hL⟩

/-- Every nonnegative opening of a strict core lies in the graph domain.
No connectedness or uniform smallness condition on the opening is needed. -/
theorem rowFamily_good {Z : Data} {u : Chart}
    (hZ : Positive Z) (h : Z.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1)
    (hu : u ∈ strict) (ht : ∀ i, 0 ≤ u i (opening i)) : (rowFamily Z).Good u := by
  apply rowFamily_good_of_brackets h (rowSource_denominator_pos hZ hu ht).ne'
  intro i
  fin_cases i
  · exact (rowSource_left_pos hZ hu ht).ne'
  · exact (rowSource_left_pos hZ hu ht).ne'
  · exact (rowSource_right_pos hZ hu ht).ne'
  · exact (rowSource_right_pos hZ hu ht).ne'

end Boundary.Pivot
