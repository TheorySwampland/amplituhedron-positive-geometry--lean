import Boundary.Chart

/-! # Matrix graph entries as affine coordinates -/

noncomputable section

namespace Boundary.Pivot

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

end Boundary.Pivot
