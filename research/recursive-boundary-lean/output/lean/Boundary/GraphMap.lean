import Boundary.Inverse
import Boundary.Flatten
import Boundary.MatrixRational

/-! # The rational row map and its inverse

Write every matrix entry as a single fraction on the corresponding
determinant domain. No choice of a neighborhood is used in these formulas. -/

noncomputable section

namespace Boundary.Pivot

open Matrix Boundary.Affine
attribute [local irreducible] Matrix.det Matrix.inv
set_option maxHeartbeats 100000

theorem rat_unflatten {S : Set Coord} (i j : Fin 4) :
    RatOn S (fun v => unflatten v i j) :=
  RatOn.coord (i, j)

namespace Family

variable (A : Family) {S : Set Coord}

theorem rat_P (i j : Fin 4) :
    RatOn S (fun v => A.P (unflatten v) i j) :=
  (RatOn.const (A.bP i j)).add
    (RatOn.vecMul (v := fun v => unflatten v i) (A := fun _ => A.LP i)
      (rat_unflatten i) (fun k l => RatOn.const (A.LP i k l)) j)

theorem rat_F (i j : Fin 4) :
    RatOn S (fun v => A.F (unflatten v) i j) :=
  (RatOn.const (A.bF i j)).add
    (RatOn.vecMul (v := fun v => unflatten v i) (A := fun _ => A.LF i)
      (rat_unflatten i) (fun k l => RatOn.const (A.LF i k l)) j)

theorem rat_M (i k l : Fin 4) :
    RatOn S (fun v => A.M (unflatten v) i k l) :=
  (RatOn.const (A.LF i k l)).sub
    (RatOn.matrix_mul (A := fun _ => A.LP i) (B := unflatten)
      (fun r s => RatOn.const (A.LP i r s)) rat_unflatten k l)

/-- Rational forward coordinates on the entire pivot domain, even if
the inverse is undefined at some points of the image. -/
theorem rat_forward (hp : ∀ v ∈ S, (A.P (unflatten v)).det ≠ 0) (i j : Fin 4) :
    RatOn S (fun v => A.forward (unflatten v) i j) :=
  RatOn.matrix_mul (A := fun v => (A.P (unflatten v))⁻¹)
    (B := fun v => A.F (unflatten v))
    (RatOn.matrix_inv (A := fun v => A.P (unflatten v)) A.rat_P hp) A.rat_F i j

/-- Rational reconstruction row by row. Only the indicated row system
needs to be nonsingular for the corresponding inverse coordinates. -/
theorem rat_inverse (i : Fin 4) (hm : ∀ y ∈ S, (A.M (unflatten y) i).det ≠ 0)
    (j : Fin 4) : RatOn S (fun y => A.inverse (unflatten y) i j) :=
  RatOn.vecMul (v := fun y => A.bP i ᵥ* unflatten y - A.bF i)
    (A := fun y => (A.M (unflatten y) i)⁻¹)
    (fun k => (RatOn.vecMul (v := fun _ => A.bP i) (A := unflatten)
      (fun l => RatOn.const (A.bP i l)) rat_unflatten k).sub (RatOn.const (A.bF i k)))
    (RatOn.matrix_inv (A := fun y => A.M (unflatten y) i) (A.rat_M i) hm) j

end Family
end Boundary.Pivot
