import Projection.RealLine
import Projection.RealOperation

/-!
# The literal A.1 operations on the real and complex projective spaces

The real embedding is closed, and identifies the full real loci. The
complex comparison carries maximal irreducibles and Krull dimension.
There is no parent regularity premise in these comparisons.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology Pivot Pivot.Plucker

local instance : TopologicalSpace (CLine Label) := zariski Label
attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

theorem inside_eq {ι : Type} (X : Set (CLine ι)) (S : Set (RLine ι)) :
    inside X S = Affine.ri (real X) S := by
  rw [inside,← Affine.ri_subtype]
  apply image_preimage_eq_of_subset
  rw [Subtype.range_val]
  exact fun _ h => h.1

theorem regularize_eq {ι : Type} (X : Set (CLine ι)) (S : Set (RLine ι)) :
    regularize X S = real X ∩ closure (inside X S) := by
  rw [regularize,inside_eq,← Affine.closure_ri_subtype]
  apply image_preimage_eq_of_subset
  rw [Subtype.range_val]
  exact inter_subset_left

theorem inside_model (X : Cone) (S : Set Plane) :
    inside (model X.val) (embed '' S) = embed '' ABL.inside (ABL.real X) S := by
  rw [inside_eq,ABL.inside_eq,real_model,ABL.relative_complement,ABL.relative_complement,
    image_sdiff embed_injective,image_inter embed_injective,← embed_closed.closure_image_eq,
    image_sdiff embed_injective]

theorem regularize_model (X : Cone) (S : Set Plane) :
    regularize (model X.val) (embed '' S) = embed '' ABL.regularize (ABL.real X) S := by
  rw [regularize_eq,ABL.regularize_eq,← ABL.inside_eq,inside_model,real_model,
    image_inter embed_injective,embed_closed.closure_image_eq]

theorem boundary_model (X : Cone) (S : Set Plane) :
    boundary (model X.val) (embed '' S) = embed '' ABL.boundarySet X S := by
  rw [boundary,inside_model,ABL.boundarySet,image_sdiff embed_injective]

theorem piece_model (X : Cone) (S : Set Plane) (Y : Cone) :
    piece (model X.val) (embed '' S) (model Y.val) = embed '' ABL.boundaryPiece X S Y := by
  rw [piece,boundary_model,real_model,← image_inter embed_injective,regularize_model]
  rfl

def allFrames (D : Set Plane) := toComplex '' {A : Frame | ∃ p ∈ D, rowSpace A = p.space}

theorem full_of_mem_allFrames {D : Set Plane} {Y : CFrame} (h : Y ∈ allFrames D) : Full Y := by
  obtain ⟨A,⟨p,_,he⟩,rfl⟩ := h
  exact full_of_dimension (by rw [he,p.dimension])

theorem inclusion_model (D : Set Plane) : inclusion '' (embed '' D) = model (allFrames D) := by
  ext x
  rw [mem_model]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨A,rfl⟩ := plane_surjective p
    rw [embed_frame,inclusion_frame]
    exact ⟨_,⟨A.val,⟨plane A,hp,rfl⟩,rfl⟩,_,rfl⟩
  · rintro ⟨_,⟨A,⟨p,hp,he⟩,rfl⟩,hf,rfl⟩
    let D' : FullFrame := ⟨A,by rw [he,p.dimension]⟩
    refine ⟨_,⟨p,hp,rfl⟩,?_⟩
    rw [← (show plane D' = p from Plane.ext he),embed_frame,inclusion_frame]

theorem algebraic_model (X : Cone) (S : Set Plane) :
    algebraic (model X.val) (embed '' S) = model (ABL.algebraicSet X S) := by
  rw [algebraic,boundary_model,inclusion_model,model_closure (fun _ h => full_of_mem_allFrames h)]
  rfl

theorem divisor_model {X Y : Cone} {S : Set Plane} {n : ℕ} (h : ABL.child X S Y n) :
    divisor (model X.val) (embed '' S) (model Y.val) n := by
  rw [divisor,algebraic_model,dimension_model]
  exact ⟨model_mono h.1,model_component h.2.1,h.2.2⟩

theorem atlas_model {X : Cone} {S : Set Plane} {n : ℕ} :
    atlas n (model X.val) (embed '' S) ↔
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (ABL.inside (ABL.real X) S)) := by
  rw [atlas,inside_model]
  let e := embed_closed.toIsEmbedding.homeomorphImage (ABL.inside (ABL.real X) S)
  constructor
  · rintro ⟨h⟩
    exact ⟨e.symm.chartedSpace⟩
  · rintro ⟨h⟩
    exact ⟨e.chartedSpace⟩

end Boundary.Projective
