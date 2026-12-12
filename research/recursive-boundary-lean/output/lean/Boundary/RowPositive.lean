import Boundary.ParameterOpen
import Boundary.Bracket

/-!
# Positive row frames and nonzero chart determinants

In label order 3, 6, 7, 10 the submatrix is the identity for all parameters.
These columns avoid both auxiliary brackets. A different positive term,
on labels 1, 2, 7, 9, certifies the physical denominator.
-/

noncomputable section

namespace Boundary.Pivot

attribute [local irreducible] Matrix.det Positive

variable {Z : Data} {u : Chart}

theorem rowSource_pivot (u : Chart) :
    (rowSource u).submatrix id ![2, 5, 6, 9] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rowSource_pivot_minor (u : Chart) :
    0 < ((rowSource u).submatrix id ![2, 5, 6, 9]).det := by
  rw [rowSource_pivot, Matrix.det_one]
  exact zero_lt_one

theorem rowSource_pivot_strict : StrictMono (![2, 5, 6, 9] : Fin 4 → Fin 10) := by
  unfold StrictMono
  decide

theorem rowSource_minor (hu : u ∈ strict) (T : Fin 4 → Fin 10) :
    ((openSource (getA u) (getB u) (getX u) (getT u)).submatrix id T).det =
      (scale (getX u)).det * ((rowSource u).submatrix id T).det := by
  rw [openSource_get hu]
  exact Matrix.det_mul (scale (getX u)) ((rowSource u).submatrix id T)

theorem rowSource_nonnegative (hu : u ∈ strict) (ht : ∀ i, 0 ≤ u i (opening i)) :
    Nonnegative (rowSource u) := by
  have h : StrictCore (getA u) (getB u) (getX u) := hu
  have ht' : ∀ i, 0 ≤ getT u i := fun i => (getT_nonneg_iff hu i).mpr (ht i)
  intro T hT
  apply (mul_nonneg_iff_of_pos_left (scale_det_pos h.hx)).mp
  rw [← rowSource_minor hu]
  exact openSource_nonnegative h ht' T hT

theorem rowSource_sourceFrame (hu : u ∈ strict) (ht : ∀ i, 0 ≤ u i (opening i)) :
    SourceFrame (rowSource u) :=
  ⟨rowSource_nonnegative hu ht, _, rowSource_pivot_strict, rowSource_pivot_minor u⟩

theorem rowSource_denom_minor (hu : u ∈ strict) :
    0 < ((rowSource u).submatrix id denomCols).det := by
  have h : StrictCore (getA u) (getB u) (getX u) := hu
  apply (mul_pos_iff_of_pos_left (scale_det_pos h.hx)).mp
  rw [← rowSource_minor hu]
  exact openSource_denom_pos h (getT u)

theorem rowSource_left_pos (hZ : Positive Z) (hu : u ∈ strict)
    (ht : ∀ i, 0 ≤ u i (opening i)) :
    0 < bracket (rowSource u * Z) Z ![0, 1, 3, 4] :=
  bracket_pos (I := ![0, 1, 3, 4]) hZ (rowSource_nonnegative hu ht)
    (by unfold TwoPairs StrictMono; decide)
    rowSource_pivot_strict (by decide) (rowSource_pivot_minor u)

theorem rowSource_right_pos (hZ : Positive Z) (hu : u ∈ strict)
    (ht : ∀ i, 0 ≤ u i (opening i)) :
    0 < bracket (rowSource u * Z) Z ![0, 1, 7, 8] :=
  bracket_pos (I := ![0, 1, 7, 8]) hZ (rowSource_nonnegative hu ht)
    (by unfold TwoPairs StrictMono; decide)
    rowSource_pivot_strict (by decide) (rowSource_pivot_minor u)

theorem rowSource_denominator_pos (hZ : Positive Z) (hu : u ∈ strict)
    (ht : ∀ i, 0 ≤ u i (opening i)) :
    0 < bracket (rowSource u * Z) Z ![2, 3, 4, 5] :=
  bracket_pos (I := ![2, 3, 4, 5]) hZ (rowSource_nonnegative hu ht)
    (by unfold TwoPairs StrictMono; decide)
    denomCols_strictMono (by decide) (rowSource_denom_minor hu)

end Boundary.Pivot
