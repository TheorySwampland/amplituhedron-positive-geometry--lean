import Boundary.ActualTrace

/-!
# Real interior patches on every face in the flag

The active part of a frozen slice is in the child's real interior. It
already cuts out exactly the child's complex equations. No assumption
of smoothness at other real points of the child is used.
-/

noncomputable section

namespace Boundary.Orthant

open Set Filter Topology Boundary.Affine Pivot

variable {W : Window Idx} {J K : Finset Idx} {S T : Set Coord}

theorem active_inside (h : Orthant W K S) (step : Follows W K S J (W.face J) T)
    {u : Coord} (hu : u ∈ active W K J) (hj : u ∈ slice W.base J) :
    W.e u ∈ ri (realLocus (W.face J)) T := by
  have hy := W.e.map_source (W.subset hu.1)
  refine ⟨W.face_mem hu.1 hj,eventually_nhdsWithin_iff.mpr ?_⟩
  have hop := W.e.isOpen_inter_preimage_symm (active_open W K J)
  have ht : W.e.symm (W.e u) ∈ active W K J := by rwa [W.e.left_inv (W.subset hu.1)]
  filter_upwards [hop.eventually_mem ⟨hy,ht⟩] with y hwide hQ
  have hfr := W.face_inv hwide.1 hQ
  have hz := step.contains _ hwide.2.1 hfr (h.active_nonneg hwide.2 hfr)
  rwa [W.e.right_inv hwide.1] at hz

theorem face_generated (h : Orthant W K S) (step : Follows W K S J (W.face J) T) :
    (W.face J).asIdeal = equations (ri (realLocus (W.face J)) T) := by
  refine le_antisymm (subset_realLocus_iff.mp fun _ hx => hx.1) ?_
  have he := W.face_eq_of_patch (active_open W K J) (fun _ hx => hx.1) (h.active_nonempty J)
  refine le_trans ?_ he.ge
  apply MvPolynomial.vanishingIdeal_anti_mono
  apply image_mono
  rintro _ ⟨u,⟨hu,hj⟩,rfl⟩
  exact h.active_inside step hu hj

theorem active_patch (h : Orthant W K S) (step : Follows W K S J (W.face J) T)
    {n : ℕ} (hd : dim (W.face J) = n) :
    HasPatch (ri (realLocus (W.face J)) T) n := by
  have hc : Fintype.card {i : Idx // i ∉ J} = n := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ J),Fintype.card_coe]
    rw [Window.dim_exact] at hd
    exact_mod_cast hd
  let e := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hc.symm)
  obtain ⟨u,hu,hsl⟩ := h.active_nonempty J
  have he : ∀ y ∈ W.e.target, W.e.symm y ∈ active W K J →
      (y ∈ ri (realLocus (W.face J)) T ↔ ∀ i ∈ J, W.e.symm y i = u i) := by
    intro y hy ha
    constructor
    · exact fun ht i hi => (W.face_inv hy ht.1 i hi).trans (hsl i hi).symm
    · intro hm
      have hs : W.e.symm y ∈ slice W.base J := fun i hi => (hm i hi).trans (hsl i hi)
      have hi := h.active_inside step ha hs
      rwa [W.e.right_inv hy] at hi
  obtain ⟨_,U,hU,_,hV⟩ := SlicePatch.exists_patch u e W.e (active_open W K J) hu
    (fun _ hz => W.subset hz.1) he
  exact ⟨U,hU,hV⟩

end Boundary.Orthant
