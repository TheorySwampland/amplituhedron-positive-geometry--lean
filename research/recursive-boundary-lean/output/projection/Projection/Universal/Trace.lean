import Projection.Universal.Pencil
import Projection.Universal.Compatibility
import Boundary.ActualTrace

/-!
# The entire central family and an open piece of the third boundary

Use two different frames over the same external matrix. Negative
perturbation gives a closed-wall open image and hence polynomial
continuation. Positive perturbation gives the actual third boundary
and the negative discriminant there.
-/

noncomputable section

namespace Boundary.Universal

open Filter Topology Set Boundary.Affine FourStep Pivot Reach

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

variable {Z : Data} (hz : Positive Z)

theorem central_family (y : Coord) (hy : central y) :
    y ∈ realLocus ((physicalWindow hz).face walls) := by
  obtain ⟨D,hd,hd'⟩ := closed_image (ordered hz)
  rw [← centralGraph_bottom hy]
  refine centralGraph_mem_of_eventually (g := graphOf D) ?_ _
  refine hd'.mono ?_
  intro g hg
  have hs : fourthChart (normalized Z) ⊆ realLocus ((physicalWindow hz).face walls) :=
    subset_realLocus_iff.mpr (((physicalWindow hz).face_equations walls).trans
      (congrArg equations (fourth_patch_eq hz))).le
  apply closure_minimal hs (realLocus_closed _)
  exact centralGraph_mem_fourthChart_closure (D := D) hd.ne'
    (centerFrame_mem_closed_closure hz hg)

theorem boundary_patch :
    ∃ p : Coord, central p ∧
      Transversal.Valid (bottomExt p) (leafNine Z) (leafTen Z) ∧
      ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary ((physicalWindow hz).face third)
        (S₃ (physicalWindow hz) (region (normalized Z))) := by
  obtain ⟨D,hd,hv,ho⟩ := opened (ordered hz)
  refine ⟨centralGraph (graphOf D),central_centralGraph _,?_,?_⟩
  · rw [bottomExt_eq_graphFrame,bottom_centralGraph,← normalize_eq_graphFrame hd.ne']
    exact hv
  have hc := continuous_bottom.tendsto (centralGraph (graphOf D))
  rw [bottom_centralGraph] at hc
  refine (hc.eventually ho).mono ?_
  intro y hg hy
  apply trace_boundary (normalized_positive (n := 8) hz) (headBlock_normalized (n := 8) hz) hy
  rw [← centralGraph_bottom hy]
  exact centralGraph_mem_thirdChart_closure (D := D) hd.ne' (centerFrame_mem_closure hz hg)

theorem locus_patch :
    ∃ p : Coord, central p ∧ ∀ᶠ y in 𝓝 p,
      (y ∈ realLocus ((physicalWindow hz).face walls) ↔ central y) ∧
      (y ∈ ri (realLocus ((physicalWindow hz).face walls))
        (S₄ (physicalWindow hz) (region (normalized Z))) ↔ central y) ∧
      Transversal.Valid (bottomExt y) (leafNine Z) (leafTen Z) := by
  obtain ⟨p,hp,hv,hb⟩ := boundary_patch hz
  have he := ((physicalWindow hz).face_equations walls).trans (congrArg equations (fourth_patch_eq hz))
  have hr := eventually_central_of_fourLeafRows he (by
    rintro _ ⟨a,b,x,_,hn,rfl⟩
    exact fourLeafRows_normalized_sparse hz hn) hv
  have hm := eventually_central_equalities (central_family hz) hr hb
  have ht := Transversal.Valid.eventually (p := p) (E := bottomExt)
    (u := fun _ => leafNine Z) (v := fun _ => leafTen Z) hv
    continuous_bottomExt.continuousAt continuousAt_const continuousAt_const
  exact ⟨p,hp,(hm.and ht).mono fun _ h => ⟨h.1.1,h.1.2.2,h.2⟩⟩

include hz in
theorem two_patches : TwoPatches (normalized Z) := by
  intro hM hi
  have h := actual_orthant hM hi
  obtain ⟨_,V,hV,_,hv⟩ := h.with_closure.last_face_patch (real_traces h).four
    (Fintype.equivOfCardEq ((Fintype.card_fin 12).trans free_card.symm))
  obtain ⟨p,hp,he⟩ := locus_patch hz
  obtain ⟨U,hU,_,hu⟩ := exists_eight_patch hp (he.mono fun _ hx => hx.2.1)
  obtain ⟨p',hp',hv',hb⟩ := boundary_patch hz
  have hq := ((physicalWindow hz).face_equations walls).trans (congrArg equations (fourth_patch_eq hz))
  have hr := eventually_central_of_fourLeafRows hq (by
    rintro _ ⟨a,b,x,_,hn,rfl⟩
    exact fourLeafRows_normalized_sparse hz hn) hv'
  refine ⟨?_,⟨U,hU,hu⟩,⟨V,hV,hv⟩,not_chart_of_central_patch (by decide : 8 < 12)
    (central_family hz _ hp') hr hb⟩
  rw [Window.dim_exact,show walls.card = 4 by decide]
  norm_num [Idx,Fintype.card_prod]

end Boundary.Universal
