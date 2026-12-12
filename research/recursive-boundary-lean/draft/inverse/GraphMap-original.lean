import Boundary.Inverse
import Boundary.Chart
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Open domains for the row-family graph map

The source restrictions require only five nonvanishing determinants. The
target restrictions are those of the inverse system and the pivot of its
reconstruction. These sets are open for the Euclidean topology.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix Set Filter Topology

def flatten (u : Chart) : Coord := fun ij => u ij.1 ij.2

def unflatten (v : Coord) : Chart := Matrix.of fun i j => v (i, j)

@[simp] theorem flatten_unflatten (v : Coord) : flatten (unflatten v) = v := rfl

@[simp] theorem unflatten_flatten (u : Chart) : unflatten (flatten u) = u := rfl

theorem continuous_flatten : Continuous flatten :=
  continuous_pi fun ij => continuous_id.matrix_elem ij.1 ij.2

theorem continuous_unflatten : Continuous unflatten :=
  continuous_matrix fun i j => continuous_apply (i, j)

def flattenHomeomorph : Chart ≃ₜ Coord where
  toFun := flatten
  invFun := unflatten
  left_inv := unflatten_flatten
  right_inv := flatten_unflatten
  continuous_toFun := continuous_flatten
  continuous_invFun := continuous_unflatten

namespace Family

variable (A : Family)

theorem continuous_P : Continuous A.P := by
  apply continuous_pi
  intro i
  exact continuous_const.add ((continuous_apply i).matrix_vecMul continuous_const)

theorem continuous_F : Continuous A.F := by
  apply continuous_pi
  intro i
  exact continuous_const.add ((continuous_apply i).matrix_vecMul continuous_const)

theorem continuous_M (i : Fin 4) : Continuous (fun y => A.M y i) :=
  continuous_const.sub (continuous_const.matrix_mul continuous_id)

private theorem cont_inv {y : Chart} (h : y.det ≠ 0) : ContinuousAt Inv.inv y :=
  continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)

theorem continuousAt_forward {u : Chart} (h : (A.P u).det ≠ 0) : ContinuousAt A.forward u :=
  ((cont_inv h).comp A.continuous_P.continuousAt).mul A.continuous_F.continuousAt

theorem continuousAt_inverse {y : Chart} (h : ∀ i, (A.M y i).det ≠ 0) :
    ContinuousAt A.inverse y := by
  apply continuousAt_pi'
  intro i
  have hc : Continuous (fun z : Chart => A.bP i ᵥ* z - A.bF i) :=
    (continuous_const.matrix_vecMul continuous_id).sub continuous_const
  have hm : Continuous (fun p : (Fin 4 → ℝ) × Chart => p.1 ᵥ* p.2) :=
    continuous_fst.matrix_vecMul continuous_snd
  exact hm.continuousAt.comp
    (hc.continuousAt.prodMk ((cont_inv (h i)).comp (A.continuous_M i).continuousAt))

theorem isOpen_good : IsOpen {u | A.Good u} := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have h : A.Good u := hu
  change ∀ᶠ v in 𝓝 u, (A.P v).det ≠ 0 ∧ ∀ i, (A.M (A.forward v) i).det ≠ 0
  refine (A.continuous_P.matrix_det.continuousAt.eventually_ne h.1).and ?_
  refine eventually_all.mpr fun i => ?_
  exact ((A.continuous_M i).matrix_det.continuousAt.comp
    (A.continuousAt_forward h.1)).eventually_ne (h.2 i)

theorem isOpen_target : IsOpen {y | A.Target y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h : A.Target y := hy
  change ∀ᶠ z in 𝓝 y, (A.P (A.inverse z)).det ≠ 0 ∧ ∀ i, (A.M z i).det ≠ 0
  refine ((A.continuous_P.matrix_det.continuousAt.comp
    (A.continuousAt_inverse h.2)).eventually_ne h.1).and ?_
  exact eventually_all.mpr fun i =>
    (A.continuous_M i).matrix_det.continuousAt.eventually_ne (h.2 i)

/-- The graph map as a partial homeomorphism before flattening. -/
def graphEquiv : OpenPartialHomeomorph Chart Chart where
  toFun := A.forward
  invFun := A.inverse
  source := {u | A.Good u}
  target := {y | A.Target y}
  map_source' := fun _ h => A.target_forward h
  map_target' := fun _ h => A.good_inverse h
  left_inv' := fun _ h => A.inverse_forward h
  right_inv' := fun _ h => A.forward_inverse h
  continuousOn_toFun := fun _ h => (A.continuousAt_forward h.1).continuousWithinAt
  continuousOn_invFun := fun _ h => (A.continuousAt_inverse h.2).continuousWithinAt
  open_source := A.isOpen_good
  open_target := A.isOpen_target

/-- The same map in the coordinate space of the affine recursion. -/
def coordEquiv : OpenPartialHomeomorph Coord Coord where
  toFun := fun v => flatten (A.forward (unflatten v))
  invFun := fun y => flatten (A.inverse (unflatten y))
  source := {v | A.Good (unflatten v)}
  target := {y | A.Target (unflatten y)}
  map_source' := fun _ h => A.target_forward h
  map_target' := fun _ h => A.good_inverse h
  left_inv' := fun v h => congrArg flatten (A.inverse_forward (u := unflatten v) h)
  right_inv' := fun y h => congrArg flatten (A.forward_inverse (y := unflatten y) h)
  continuousOn_toFun := fun v h => (continuous_flatten.continuousAt.comp
    ((A.continuousAt_forward (u := unflatten v) h.1).comp
      continuous_unflatten.continuousAt)).continuousWithinAt
  continuousOn_invFun := fun y h => (continuous_flatten.continuousAt.comp
    ((A.continuousAt_inverse (y := unflatten y) h.2).comp
      continuous_unflatten.continuousAt)).continuousWithinAt
  open_source := A.isOpen_good.preimage continuous_unflatten
  open_target := A.isOpen_target.preimage continuous_unflatten

@[simp] theorem coordEquiv_apply (v : Coord) :
    A.coordEquiv v = flatten (A.forward (unflatten v)) := rfl

@[simp] theorem coordEquiv_symm_apply (y : Coord) :
    A.coordEquiv.symm y = flatten (A.inverse (unflatten y)) := rfl

@[simp] theorem mem_coordEquiv_source (v : Coord) :
    v ∈ A.coordEquiv.source ↔ A.Good (unflatten v) := Iff.rfl

@[simp] theorem mem_coordEquiv_target (y : Coord) :
    y ∈ A.coordEquiv.target ↔ A.Target (unflatten y) := Iff.rfl

end Family
end Boundary.Pivot
