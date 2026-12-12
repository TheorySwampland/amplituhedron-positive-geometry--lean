import Boundary.Pencil

/-!
# Fractions for the quadratic pencil

Only the domain of the two graph pivots is needed. The sign of the
discriminant and the choice of the coordinate used as denominator remain
independent of this domain.
-/

noncomputable section

namespace Boundary.Normal

open Boundary.Affine Transversal QuotientEquation
open Reach (Leaf)

variable {S : Set Coord}

private theorem projectedCoord (u : Leaf) (i : Fin 4) :
    RatOn S (fun y => project (bottomExt y) u i) := by
  change RatOn S (fun y => u i.castSucc.castSucc -
    bottomExt y (i.castAdd 2) 0 * u 4 - bottomExt y (i.castAdd 2) 1 * u 5)
  simp only [bottomExt_free,bottom]
  exact ((RatOn.const (S := S) (u i.castSucc.castSucc)).sub
    ((RatOn.coord ((0 : Fin 2).succ.succ,i)).mul (RatOn.const (u 4)))).sub
      ((RatOn.coord ((1 : Fin 2).succ.succ,i)).mul (RatOn.const (u 5)))

private theorem blockGraph (u v : Leaf)
    (h : ∀ y ∈ S, (left (project (bottomExt y) u) (project (bottomExt y) v)).det ≠ 0)
    (i j : Fin 2) :
    RatOn S (fun y => graph (project (bottomExt y) u) (project (bottomExt y) v) i j) := by
  refine RatOn.matrix_mul
    (A := fun y => right (project (bottomExt y) u) (project (bottomExt y) v))
    (B := fun y => (left (project (bottomExt y) u) (project (bottomExt y) v))⁻¹) ?_
    (RatOn.matrix_inv (A := fun y => left (project (bottomExt y) u) (project (bottomExt y) v))
      ?_ h) i j
  · intro r s
    fin_cases r <;> fin_cases s
    · exact projectedCoord u 2
    · exact projectedCoord v 2
    · exact projectedCoord u 3
    · exact projectedCoord v 3
  · intro r s
    fin_cases r <;> fin_cases s
    · exact projectedCoord u 0
    · exact projectedCoord v 0
    · exact projectedCoord u 1
    · exact projectedCoord v 1

def discAt (u v : Leaf) (y : Coord) : ℝ :=
  disc (third (bottomExt y)) (fourth (bottomExt y) u v)

def numAt (u v : Leaf) (r : Fin 2) (y : Coord) : ℝ :=
  numerator (third (bottomExt y)) (fourth (bottomExt y) u v) (topRow y r)

theorem rational_pencil (u v : Leaf) (r : Fin 2) :
    RatOn {y | gate u v y ≠ 0} (numAt u v r) ∧
      RatOn {y | gate u v y ≠ 0} (discAt u v) := by
  let S := {y | gate u v y ≠ 0}
  let A := fun y => third (bottomExt y)
  let B := fun y => fourth (bottomExt y) u v
  have ha (i j : Fin 2) : RatOn S (fun y => A y i j) :=
    blockGraph e₄ e₅ (fun y hy => ((gate_ne (u := u) (v := v) (y := y)).mp hy).h3) i j
  have hb (i j : Fin 2) : RatOn S (fun y => B y i j) :=
    blockGraph u v (fun y hy => ((gate_ne (u := u) (v := v) (y := y)).mp hy).h4) i j
  have h₀ := ((ha 0 0).mul (hb 1 0)).sub ((ha 1 0).mul (hb 0 0))
  have h₁ := ((((ha 0 0).mul (hb 1 1)).add ((ha 0 1).mul (hb 1 0))).sub
    ((ha 1 0).mul (hb 0 1))).sub ((ha 1 1).mul (hb 0 0))
  have h₂ := ((ha 0 1).mul (hb 1 1)).sub ((ha 1 1).mul (hb 0 1))
  have ht (j : Fin 4) : RatOn S (fun y => topRow y r j) := RatOn.coord (r.castAdd 2,j)
  exact ⟨(h₁.mul (ht 0)).add (((RatOn.const 2).mul h₂).mul (ht 1)),
    (h₁.pow 2).sub (((RatOn.const 4).mul h₀).mul h₂)⟩

end Boundary.Normal
