import Boundary.Smoothing
import Boundary.FrameCover
import Boundary.Normalize

/-!
# The full image lies in the closure of its ordinary interior

At a strictly positive frame, a continuous linear section of right
multiplication by Z lifts a neighborhood of the target to the positive
source. General nonnegative frames are limits of strict ones.
-/

noncomputable section

namespace Boundary.Pivot

open Set Filter Topology Matrix

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {Z : Data}

theorem external_retraction (hz : Positive Z) :
    ∃ L : Mat 8 10 ℝ, L * Z = 1 := by
  let f : Fin 8 → Fin 10 := fun i => i.castSucc.castSucc
  let L : Mat 8 10 ℝ := (1 : Mat 10 10 ℝ).submatrix f id
  have he : L * Z = headBlock Z := Matrix.one_submatrix_mul f (Equiv.refl _) Z
  exact ⟨(headBlock Z)⁻¹ * L,by
    rw [Matrix.mul_assoc,he,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (headBlock_pos (n := 8) hz).ne')]⟩

abbrev SourcePoints := {A : Source // SourceFrame A}

def targetFrame (hz : Positive Z) (C : SourcePoints) : FullFrame :=
  ⟨C.val * Z,by
    rw [rowSpace,Matrix.finrank_span_range_row]
    exact product_full_rank (by decide) (by decide) C.property hz⟩

theorem continuous_targetFrame (hz : Positive Z) : Continuous (targetFrame hz) := by
  have h : Continuous (fun C : SourcePoints => C.val * Z) :=
    continuous_subtypeVal.matrix_mul continuous_const
  exact h.subtype_mk _

theorem strict_interior (hz : Positive Z) (C : SourcePoints) (hc : StrictFrame C.val) :
    plane (targetFrame hz C) ∈ interior (amplituhedron Z) := by
  obtain ⟨L,hL⟩ := external_retraction hz
  obtain ⟨B,hB,U,hU,x,hx⟩ := graph_through (targetFrame hz C)
  change U * (lift (unflatten x) * B) = C.val * Z at hx
  let Y : Coord → Frame := fun y => U * (lift (unflatten y) * B)
  let A : Coord → Source := fun y => C.val + (Y y - C.val * Z) * L
  have cy : Continuous Y := continuous_const.matrix_mul
    ((continuous_lift.comp continuous_unflatten).matrix_mul continuous_const)
  have ca : Continuous A := continuous_const.add
    ((cy.sub continuous_const).matrix_mul continuous_const)
  have hax : A x = C.val := by
    simp only [A,Y,hx,sub_self,Matrix.zero_mul,add_zero]
  have he : ∀ y, A y * Z = Y y := by
    intro y
    rw [show A y = C.val + (Y y - C.val * Z) * L from rfl,
      Matrix.add_mul,Matrix.mul_assoc,hL,Matrix.mul_one,add_sub_cancel]
  have op : IsOpen (A ⁻¹' {T | StrictFrame T}) := strictFrame_open.preimage ca
  have hsubset : graphPoint B hB '' (A ⁻¹' {T | StrictFrame T}) ⊆ amplituhedron Z := by
    rintro _ ⟨y,hy,rfl⟩
    have hpos : StrictFrame (A y) := hy
    refine ⟨A y,hpos.source (by decide),?_⟩
    rw [he]
    exact rowSpace_mul_left _ _ hU
  apply interior_maximal hsubset ((graphPoint_isOpenEmbedding B hB).isOpenMap _ op)
  refine ⟨x,?_,Plane.ext ?_⟩
  · change StrictFrame (A x)
    rwa [hax]
  · change rowSpace (lift (unflatten x) * B) = rowSpace (C.val * Z)
    rw [← hx,rowSpace_mul_left _ _ hU]

theorem image_subset_closure_interior (hz : Positive Z) :
    amplituhedron Z ⊆ closure (interior (amplituhedron Z)) := by
  rintro p ⟨A,hA,he⟩
  let a : SourcePoints := ⟨A,hA⟩
  let f := plane ∘ targetFrame hz
  have hf : Continuous f := plane_quotient.continuous.comp (continuous_targetFrame hz)
  have ha : a ∈ closure {C : SourcePoints | StrictFrame C.val} := by
    rw [closure_subtype]
    have hsub : {T : Source | StrictFrame T} ⊆
        (Subtype.val : SourcePoints → Source) '' {C | StrictFrame C.val} :=
      fun T h => ⟨⟨T,StrictFrame.source h (by decide)⟩,h,rfl⟩
    exact closure_mono hsub (strict_dense hA)
  have hfi : f '' {C : SourcePoints | StrictFrame C.val} ⊆ interior (amplituhedron Z) := by
    rintro _ ⟨C,hc,rfl⟩
    exact strict_interior hz C hc
  have heq : f a = p := Plane.ext he
  rw [← heq]
  exact closure_mono hfi (image_closure_subset_closure_image hf ⟨a,ha,rfl⟩)

end Boundary.Pivot
