import Boundary.Inverse
import Boundary.Flatten
import Boundary.MatrixRational
import Boundary.Bichart

/-! Alternative open-domain proof by rational coordinates. -/

noncomputable section

namespace Boundary.Pivot

open Matrix Affine Set
attribute [local irreducible] Matrix.det Matrix.inv
set_option maxHeartbeats 50000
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

private def pDomain : Set Coord := {v | (A.P (unflatten v)).det ≠ 0}
private def mDomain : Set Coord := {y | ∀ i, (A.M (unflatten y) i).det ≠ 0}

private theorem openP : IsOpen A.pDomain := by
  have hc : Continuous (fun v => (A.P (unflatten v)).det) :=
    continuousOn_univ.mp (RatOn.matrix_det
      (A := fun v => A.P (unflatten v)) (S := univ) A.rat_P).continuousOn
  exact isOpen_ne_fun hc continuous_const

private theorem openM : IsOpen A.mDomain := by
  unfold mDomain
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun v => (A.M (unflatten v) i).det) :=
    continuousOn_univ.mp (RatOn.matrix_det
      (A := fun v => A.M (unflatten v) i) (S := univ) (A.rat_M i)).continuousOn
  exact isOpen_ne_fun hc continuous_const

private def f (v : Coord) := flatten (A.forward (unflatten v))
private def g (y : Coord) := flatten (A.inverse (unflatten y))

private theorem cf : ContinuousOn A.f A.pDomain :=
  continuousOn_pi.mpr fun ij =>
    (A.rat_forward (S := A.pDomain) (fun _ h => h) ij.1 ij.2).continuousOn

private theorem cg : ContinuousOn A.g A.mDomain :=
  continuousOn_pi.mpr fun ij =>
    (A.rat_inverse (S := A.mDomain) ij.1
      (fun y hy => (show ∀ i, (A.M (unflatten y) i).det ≠ 0 from hy) ij.1) ij.2).continuousOn

def coordEquiv : OpenPartialHomeomorph Coord Coord where
  toFun := A.f
  invFun := A.g
  source := A.pDomain ∩ A.f ⁻¹' A.mDomain
  target := A.g ⁻¹' A.pDomain ∩ A.mDomain
  map_source' := fun v h => A.target_forward (u := unflatten v) h
  map_target' := fun y h => A.good_inverse (y := unflatten y) h
  left_inv' := fun v h => congrArg flatten (A.inverse_forward (u := unflatten v) h)
  right_inv' := fun y h => congrArg flatten (A.forward_inverse (y := unflatten y) h)
  continuousOn_toFun := A.cf.mono inter_subset_left
  continuousOn_invFun := A.cg.mono inter_subset_right
  open_source := A.cf.isOpen_inter_preimage A.openP A.openM
  open_target := by rw [Set.inter_comm]; exact A.cg.isOpen_inter_preimage A.openM A.openP

@[simp] theorem mem_coordEquiv_source (v : Coord) :
    v ∈ A.coordEquiv.source ↔ A.Good (unflatten v) := Iff.rfl

@[simp] theorem mem_coordEquiv_target (y : Coord) :
    y ∈ A.coordEquiv.target ↔ A.Target (unflatten y) := Iff.rfl

/-- The rational graph chart, with the Euclidean and rational domains identified. -/
def bichart : Bichart Idx where
  toOpenPartialHomeomorph := A.coordEquiv
  forward_rat := fun ij => A.rat_forward (S := A.coordEquiv.source)
    (fun v hv => ((A.mem_coordEquiv_source v).mp hv).1) ij.1 ij.2
  inverse_rat := fun ij => A.rat_inverse (S := A.coordEquiv.target) ij.1
    (fun y hy => ((A.mem_coordEquiv_target y).mp hy).2 ij.1) ij.2

@[simp] theorem mem_bichart_source (v : Coord) :
    v ∈ A.bichart.source ↔ A.Good (unflatten v) := Iff.rfl

@[simp] theorem mem_bichart_target (y : Coord) :
    y ∈ A.bichart.target ↔ A.Target (unflatten y) := Iff.rfl

@[simp] theorem bichart_toFun (v : Coord) :
    A.bichart.toFun v = flatten (A.forward (unflatten v)) := rfl

@[simp] theorem bichart_invFun (y : Coord) :
    A.bichart.invFun y = flatten (A.inverse (unflatten y)) := rfl

end Family
end Boundary.Pivot
