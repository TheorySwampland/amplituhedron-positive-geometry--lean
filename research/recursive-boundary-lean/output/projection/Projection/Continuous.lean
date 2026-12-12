import Projection.GrassTopology
import Boundary.TotalImage

/-!
# Closedness of the real image, independently of A.1

The positive external matrix gives a continuous map on the entire compact
nonnegative Grassmannian. Use the open quotient by changes of frame to
check continuity, then take the image in the Hausdorff target.
-/

noncomputable section

namespace Boundary.Pivot

open Set Topology TauCeti TauCeti.finiteGrassmannian

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {Z : Data}

def sourceEquiv : sourcePart ≃ NonnegativePlane 4 10 where
  toFun W := ⟨W.val.val,W.val.property,W.property⟩
  invFun W := ⟨⟨W.val,W.property.1⟩,W.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Use the subspace topology from the full source Grassmannian. -/
def sourceMap (hz : Positive Z) (W : sourcePart) : Plane :=
  treeMap hz (sourceEquiv W)

abbrev RepresentingRows := (frameSpan : SourceRows → SourceGrass) ⁻¹' sourcePart

def forgetRows : RepresentingRows → sourcePart :=
  sourcePart.restrictPreimage frameSpan

theorem quotient_forgetRows : IsOpenQuotientMap forgetRows :=
  isOpenQuotientMap_frameSpan.restrictPreimage sourcePart

def imageFrame (hz : Positive Z) (Y : RepresentingRows) : FullFrame :=
  ⟨Matrix.of Y.val.val * Z, by
    have he : rowSpace (Matrix.of Y.val.val) = (forgetRows Y).val.val := rfl
    rw [← treeMap_rowSpace hz
      ⟨(forgetRows Y).val.val,(forgetRows Y).val.property,(forgetRows Y).property⟩ he]
    exact Plane.dimension _⟩

theorem sourceMap_frame (hz : Positive Z) (Y : RepresentingRows) :
    sourceMap hz (forgetRows Y) = plane (imageFrame hz Y) := by
  apply Plane.ext
  exact treeMap_rowSpace hz (sourceEquiv (forgetRows Y)) (C := Matrix.of Y.val.val) rfl

theorem sourceMap_continuous (hz : Positive Z) : Continuous (sourceMap hz) := by
  apply quotient_forgetRows.isQuotientMap.continuous_iff.mpr
  have he : sourceMap hz ∘ forgetRows = plane ∘ imageFrame hz := funext (sourceMap_frame hz)
  rw [he]
  have h : Continuous (fun Y : RepresentingRows => Matrix.of Y.val.val) :=
    continuous_matrixOf.mpr
      ((continuous_subtypeVal : Continuous (fun y : SourceRows => y.val)).comp
        (continuous_subtypeVal : Continuous (fun y : RepresentingRows => y.val)))
  have hmul : Continuous (fun Y : RepresentingRows => Matrix.of Y.val.val * Z) :=
    h.matrix_mul continuous_const
  exact plane_quotient.continuous.comp (hmul.subtype_mk _)

theorem sourceMap_range (hz : Positive Z) : Set.range (sourceMap hz) = ABL.tree Z := by
  rw [ABL.tree_range hz]
  exact sourceEquiv.surjective.range_comp (treeMap hz)

theorem tree_compact (hz : Positive Z) : IsCompact (ABL.tree Z) := by
  let inst := isCompact_iff_compactSpace.mp sourcePart_compact
  rw [← sourceMap_range hz]
  exact isCompact_range (sourceMap_continuous hz)

theorem tree_closed (hz : Positive Z) : IsClosed (ABL.tree Z) := by
  let inst := planeHausdorff
  exact (tree_compact hz).isClosed

theorem chart_closed (hz : Positive Z) : IsClosed (region (normalized Z)) := by
  have hb := (headBlock_pos (n := 8) hz).ne'
  have h := (tree_closed hz).preimage (graphPoint_isOpenEmbedding (headBlock Z) hb).continuous
  rw [ABL.tree_eq,graphPoint_preimage_amplituhedron] at h
  exact h

end Boundary.Pivot
