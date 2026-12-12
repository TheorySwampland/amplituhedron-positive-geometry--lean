import Projection.ConeFormula
import Boundary.TotalImage

/-! The ordered homogeneous sign field of the actual image. -/

noncomputable section

namespace Boundary.Pivot.Projection

open Set Boundary.Affine Plucker

attribute [local irreducible] Matrix.det Positive
set_option maxRecDepth 4096

variable {Z : Data}

theorem imageCone_iff (hz : Positive Z) {A : Frame} {p : Plane}
    (ha : rowSpace A = p.space) :
    p ∈ amplituhedron Z ↔ orderedMinors A ∈ imageCone Z := by
  have hA : Module.finrank ℝ (rowSpace A) = 4 := by rw [ha,p.dimension]
  have hB (C : Source) (hc : SourceFrame C) :
      Module.finrank ℝ (rowSpace (C * Z)) = 4 := by
    rw [rowSpace,Matrix.finrank_span_range_row]
    exact product_full_rank (by decide) (by decide) hc hz
  constructor
  · rintro ⟨C,hc,he⟩
    exact ⟨C,hc,(rowSpace_eq_ordered hA (hB C hc)).mp (ha.trans he.symm)⟩
  · rintro ⟨C,hc,he⟩
    exact ⟨C,hc,((rowSpace_eq_ordered hA (hB C hc)).mpr he).symm.trans ha⟩

theorem tree_signs (hz : Positive Z) : OrderedSigns (ABL.tree Z) := by
  rw [ABL.tree_eq]
  have hf := finiteSigns_of_semialgebraic (cone_semialgebraic Z)
  refine ⟨sections (imageCone Z), sections_signs hf, ?_⟩
  intro A p ha
  rw [imageCone_iff hz ha]
  exact sections_iff (cone_scaling Z) (ordered_nonzero A p ha)

end Boundary.Pivot.Projection
