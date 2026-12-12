import Boundary.FrameRank
import Boundary.PivotTest
import Boundary.Normalize
import Boundary.Flatten

/-! # The selected graph chart of the actual row-space image -/

noncomputable section
namespace Boundary

open Boundary.Affine Pivot

attribute [local irreducible] Positive Matrix.det

def positions1278 : Positions 4 :=
  ((finSumFinEquiv (m := 4) (n := 4)).trans pivotOrder).symm

theorem positions1278_piv (i : Fin 4) :
    positions1278 (pcols i) = Sum.inl i := by
  rw [← pivotOrder_piv]
  exact ((finSumFinEquiv (m := 4) (n := 4)).trans pivotOrder).symm_apply_apply (Sum.inl i)

theorem positions1278_free (i : Fin 4) :
    positions1278 (fcols i) = Sum.inr i := by
  rw [← pivotOrder_free]
  exact ((finSumFinEquiv (m := 4) (n := 4)).trans pivotOrder).symm_apply_apply (Sum.inr i)

theorem graphFrameIn_1278 (x : Coord) :
    graphFrameIn positions1278 x = lift (unflatten x) := by
  apply frame_ext
  · rw [piv_lift]
    ext i j
    simp only [piv, graphFrameIn, Matrix.submatrix_apply, id_eq, positions1278_piv,
      Matrix.fromCols_apply_inl]
  · rw [free_lift]
    ext i j
    simp only [free, graphFrameIn, Matrix.submatrix_apply, id_eq, positions1278_free,
      Matrix.fromCols_apply_inr, unflatten, Matrix.of_apply]

/-- Use the first eight rows as a basis. This is an equality, in both
directions, of the sets of coordinates allowed by the full source. -/
theorem chartImage_1278 {Z : Data} (hZ : Positive Z) (y : Coord) :
    y ∈ chartImage (k := 4) Z (headBlock (n := 8) Z) positions1278 ↔
      ∃ C : Source, SourceFrame C ∧
        rowSpace (C * normalized (n := 8) Z) = rowSpace (lift (unflatten y)) := by
  unfold chartImage
  rw [Set.mem_setOf_eq, graphFrameIn_1278, image_chart_iff]
  exact original_image_chart_iff Z (unflatten y) (headBlock Z)
    (headBlock_pos (n := 8) hZ).ne'

end Boundary
