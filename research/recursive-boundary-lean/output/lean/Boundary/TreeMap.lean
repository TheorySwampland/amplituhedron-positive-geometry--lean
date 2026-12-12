import Boundary.ProductRank
import Boundary.PivotTopology

/-!
# The total amplituhedron map on the nonnegative Grassmannian

Use the image of a submodule under the row-vector linear map attached to Z.
This removes all dependence on the chosen nonnegative representative.
-/

noncomputable section

namespace Boundary

attribute [local irreducible] Matrix.det

variable {k m n : ℕ}

/-- A nonnegative k-plane has at least one nonnegative ordered frame.
No ordering is imposed on other frames of the same plane. -/
def NonnegativePlane (k n : ℕ) :=
  {W : Submodule ℝ (Fin n → ℝ) // Module.finrank ℝ W = k ∧
    ∃ C : Mat k n ℝ, Nonnegative C ∧ spanRows C = W}

theorem map_spanRows (C : Mat k n ℝ) (Z : Mat n m ℝ) :
    (spanRows C).map Z.vecMulLinear = spanRows (C * Z) := by
  rw [spanRows,Submodule.map_span,← Set.range_comp]
  rfl

theorem nonnegative_image_dimension {Z : Mat n m ℝ} (hkm : k ≤ m)
    (hmn : m ≤ n) (hz : Positive Z) (W : NonnegativePlane k n) :
    Module.finrank ℝ (W.val.map Z.vecMulLinear) = k := by
  obtain ⟨C,hc,he⟩ := W.property.2
  rw [← he,map_spanRows]
  exact product_plane hkm hmn hc (by rw [he,W.property.1]) hz

namespace Pivot

/-- At (4,10), this is the map on the entire source point set. -/
def treeMap {Z : Data} (hz : Positive Z) (W : NonnegativePlane 4 10) : Plane :=
  ⟨W.val.map Z.vecMulLinear,nonnegative_image_dimension (by decide) (by decide) hz W⟩

theorem treeMap_rowSpace {Z : Data} (hz : Positive Z) (W : NonnegativePlane 4 10)
    {C : Source} (h : rowSpace C = W.val) :
    (treeMap hz W).space = rowSpace (C * Z) := by
  change W.val.map Z.vecMulLinear = _
  rw [← h]
  exact map_spanRows C Z

theorem amplituhedron_range {Z : Data} (hz : Positive Z) :
    amplituhedron Z = Set.range (treeMap hz) := by
  ext Y
  constructor
  · rintro ⟨C,hc,hy⟩
    obtain ⟨hn,hr⟩ := (sourceFrame_iff_finrank C).mp hc
    let W : NonnegativePlane 4 10 := ⟨rowSpace C,hr,C,hn,rfl⟩
    exact ⟨W,Plane.ext ((treeMap_rowSpace hz W (C := C) rfl).trans hy)⟩
  · rintro ⟨W,rfl⟩
    obtain ⟨C,hc,he⟩ := W.property.2
    have hf : SourceFrame C :=
      (sourceFrame_iff_finrank C).mpr ⟨hc,by rw [he,W.property.1]⟩
    exact ⟨C,hf,(treeMap_rowSpace hz W he).symm⟩

end Pivot
end Boundary
