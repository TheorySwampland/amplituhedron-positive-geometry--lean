import Boundary.Extension

/-!
# Extracting the binary quadratic before testing its discriminant

Three minors with the same columns combine to give one coordinate times
the binary form. The other column choice gives the second coordinate.
Both vanish identically, including at points with zero first block.
-/

noncomputable section

namespace Boundary.Transversal

open Matrix

theorem pairForm_vanishes {A B : Block} {x : V}
    (h : MinorsVanish (system A B x)) : pairForm A B (x 0) (x 1) = 0 := by
  have hp (i : Fin 4) : system A B x 0 i * pairForm A B (x 0) (x 1) = 0 := by
    have hA := h ![0,1,2] ![i,2,3]
    have hB := h ![0,1,3] ![i,2,3]
    have hAB := h ![0,2,3] ![i,2,3]
    simp only [det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val,
      system, graphRow, residual] at hA hB hAB ⊢
    unfold pairForm
    linear_combination hAB + hA - hB
  by_contra hn
  have hd : x 0 = 0 := (mul_eq_zero.mp (hp 1)).resolve_right hn
  have he : -(x 1) = 0 := (mul_eq_zero.mp (hp 0)).resolve_right hn
  exact hn (by simp [hd,neg_eq_zero.mp he,pairForm,fstImage,sndImage])

def middle (A B : Block) : ℝ :=
  A 0 0 * B 1 1 + A 0 1 * B 1 0 - A 1 0 * B 0 1 - A 1 1 * B 0 0

def lastCoeff (A B : Block) : ℝ := A 0 1 * B 1 1 - A 1 1 * B 0 1

def numerator (A B : Block) (x : V) : ℝ :=
  middle A B * x 0 + 2 * lastCoeff A B * x 1

theorem pencil_square {A B : Block} {x : V}
    (h : MinorsVanish (system A B x)) :
    numerator A B x ^ 2 = disc A B * (x 0) ^ 2 := by
  have hz := pairForm_vanishes h
  unfold pairForm fstImage sndImage at hz
  unfold numerator middle lastCoeff disc discrim
  linear_combination 4 * (A 0 1 * B 1 1 - A 1 1 * B 0 1) * hz

end Boundary.Transversal
