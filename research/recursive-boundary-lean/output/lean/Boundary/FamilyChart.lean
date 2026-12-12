import Boundary.GraphMap
import Boundary.Bichart

/-!
# The row chart on open determinant domains

The same fractions used for the algebraic continuation give continuity
on the two domains. Intersecting each domain with the preimage of the other
keeps both maps defined after a round trip.
-/

noncomputable section

namespace Boundary.Pivot.Family

open Matrix Boundary.Affine Set Filter Topology

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxHeartbeats 100000

variable (A : Family)

private def pDomain : Set Coord := {v | (A.P (unflatten v)).det ≠ 0}
private def mDomain : Set Coord := {y | ∀ i, (A.M (unflatten y) i).det ≠ 0}

private theorem openP : IsOpen A.pDomain := by
  have hc : Continuous (fun v => (A.P (unflatten v)).det) :=
    continuousOn_univ.mp (RatOn.matrix_det
      (A := fun v => A.P (unflatten v)) (S := univ) A.rat_P).continuousOn
  exact isOpen_ne_fun hc continuous_const

private theorem openM : IsOpen A.mDomain := by
  unfold mDomain
  rw [Set.ofPred_forall (fun i v => (A.M (unflatten v) i).det ≠ 0)]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun v => (A.M (unflatten v) i).det) :=
    continuousOn_univ.mp (RatOn.matrix_det
      (A := fun v => A.M (unflatten v) i) (S := univ) (A.rat_M i)).continuousOn
  exact isOpen_ne_fun hc continuous_const

private def f (v : Coord) := flatten (A.forward (unflatten v))
private def g (y : Coord) := flatten (A.inverse (unflatten y))

private theorem cf : ContinuousOn A.f A.pDomain :=
  (continuousOn_pi (f := A.f)).mpr fun ij =>
    (A.rat_forward (S := A.pDomain) (fun _ h => h) ij.1 ij.2).continuousOn

private theorem cg : ContinuousOn A.g A.mDomain :=
  (continuousOn_pi (f := A.g)).mpr fun ij =>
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

end Boundary.Pivot.Family
