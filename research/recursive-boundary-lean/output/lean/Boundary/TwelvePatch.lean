import Boundary.SlicePatch
import Boundary.FourStep

/-!
# The twelve-dimensional patch of the fourth real interior

On the image of the row coordinate zone the entire real locus of the last
face lies in the induced region, since the frozen coordinates force all
four inequalities. The coordinates of the other twelve entries then
identify an open subset of that interior with an open subset of real
twelve-space.
-/

noncomputable section

open Set Topology Filter

namespace Boundary

open Affine

/-- The local formula for each selected real region, tested in target
coordinates. It uses the initial exclusion of every competing lift. -/
theorem Orthant.local_face_iff {ι : Type} {W : Window ι} {J K : Finset ι}
    {S T : Set (Point ι)} (h : Orthant W K S)
    (step : Follows W K S J (W.face J) T) (hsub : T ⊆ realLocus (W.face J))
    {u : Point ι} (hu : u ∈ W.zone) (hn : nonnegOn K u) :
    ∀ᶠ y in 𝓝 (W.e u), y ∈ T ↔
      W.e.symm y ∈ slice W.base J ∧ nonnegOn K (W.e.symm y) := by
  have htar := W.e.map_source (W.subset hu)
  have ht : Tendsto W.e.symm (𝓝 (W.e u)) (𝓝 u) := by
    simpa only [W.e.left_inv (W.subset hu)] using (W.e.continuousAt_symm htar).tendsto
  filter_upwards [W.e.open_target.eventually_mem htar,
    ht.eventually (W.isOpen_zone.eventually_mem hu), ht.eventually (h.model u hu hn)]
    with y hy hz hm
  rw [W.e.right_inv hy] at hm
  constructor
  · exact fun hT => ⟨W.face_inv hy (hsub hT), hm.mp (step.subset hT)⟩
  · rintro ⟨hs, hp⟩
    have hT := step.contains _ hz hs hp
    rwa [W.e.right_inv hy] at hT

theorem Orthant.last_face_patch {ι : Type} [DecidableEq ι]
    {W : Window ι} {J : Finset ι} {S T : Set (Point ι)}
    (h : Orthant W J S) (step : Follows W J S J (W.face J) T)
    {n : ℕ} (e : Fin n ≃ {i : ι // i ∉ J}) :
    W.e W.base ∈ ri (realLocus (W.face J)) T ∧
      ∃ U : Set (Point ι), IsOpen U ∧ W.e W.base ∈ U ∧
        ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧
          Nonempty ((ri (realLocus (W.face J)) T ∩ U : Set (Point ι)) ≃ₜ V) := by
  refine SlicePatch.exists_patch W.base e W.e W.isOpen_zone W.at_base W.subset ?_
  intro y hy hz
  constructor
  · intro hm
    exact W.face_inv hy hm.1
  · intro hs
    have hsl : W.e.symm y ∈ slice W.base J := hs
    have hQ := W.face_mem hz hsl
    rw [W.e.right_inv hy] at hQ
    refine ⟨hQ, eventually_nhdsWithin_iff.mpr ?_⟩
    have hopen := W.e.isOpen_inter_preimage_symm W.isOpen_zone
    filter_upwards [hopen.eventually_mem ⟨hy, hz⟩] with z hwide hzQ
    have hfr := W.face_inv hwide.1 hzQ
    have hn : nonnegOn J (W.e.symm z) :=
      fun i hi => ((hfr i hi).trans (h.corner i hi)).ge
    have hT := step.contains _ hwide.2 hfr hn
    rwa [W.e.right_inv hwide.1] at hT

namespace FourStep

/-- Four frozen entries of a 4 by 4 chart leave exactly twelve entries. -/
theorem free_card : Fintype.card {i : Idx // i ∉ walls} = 12 := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ walls), Fintype.card_prod, Fintype.card_fin]
  decide

/-- This statement uses the prescribed closure of the relative interior in
`S₄`. It makes no assumption of an atlas on the resulting interior. -/
theorem exists_twelve_patch {W : Window Idx} {S : Set Coord}
    (h : Orthant W walls S) (chain : Chain W S) :
    W.e W.base ∈ ri (realLocus (W.face walls)) (S₄ W S) ∧
      ∃ U : Set Coord, IsOpen U ∧ W.e W.base ∈ U ∧
        ∃ V : Set (Fin 12 → ℝ), IsOpen V ∧ V.Nonempty ∧
          Nonempty ((ri (realLocus (W.face walls)) (S₄ W S) ∩ U : Set Coord) ≃ₜ V) :=
  h.last_face_patch chain.fourthPatch
    (Fintype.equivOfCardEq ((Fintype.card_fin 12).trans free_card.symm))

end FourStep
end Boundary
