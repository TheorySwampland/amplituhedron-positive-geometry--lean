import Projection.Transport
import Projection.Minimal

/-!
# The generic assertion fails for the projective real-manifold condition

All sizes use the same projective definitions. Only the atlas and its
propagation are needed in the negative theorem. Neither the canonical form
nor normality is involved. No condition on the data outside the positive
locus is imposed.
-/

noncomputable section

namespace Boundary.Projective

open Set Filter Topology Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {n : ℕ} {X Y : Cone} {S T : Set Plane} {Z : Data}

theorem propagate (h : Atlases (n+1) (model X.val) (embed '' S))
    (hs : ABL.Step n X S Y T) : Atlases n (model Y.val) (embed '' T) := by
  have ht := h.2 _ (divisor_model hs.component)
  rw [piece_model,← hs.part] at ht
  exact ht

theorem at_four (hz : Positive Z) (h : AtlasTest 4 10 Z) : ABL.ManifoldAtFour Z := by
  rw [AtlasTest,← model_grass,tree_model hz] at h
  intro _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
  have ht := propagate (propagate (propagate (propagate h h₁) h₂) h₃) h₄
  exact atlas_model.mp ht.1

theorem fails_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ AtlasTest 4 10 Z :=
  ABL.four_near.mono fun _ h => ⟨h.1,fun g => h.2.not_manifold (at_four h.1 g)⟩

theorem open_counterexamples :
    ∃ V : Set (Mat 10 8 ℝ), IsOpen V ∧ sample ∈ V ∧
      ∀ Z ∈ V, Positive Z ∧ ¬ Atlases 16 (grass 4) (tree Z) := by
  obtain ⟨V,hV,ho,hs⟩ := eventually_nhds_iff.mp fails_near
  exact ⟨V,ho,hs,hV⟩

theorem counterexample {U : Set (Mat 10 8 ℝ)} (hu : RealZariskiOpen U) (hn : U.Nonempty) :
    ∃ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) ∧
      ¬ Atlases 16 (grass 4) (tree Z) :=
  hu.meets hn fails_near

theorem no_atlases : ¬ EverySize AtlasTest := by
  intro h
  obtain ⟨U,hu,hn,hg⟩ := h 4 10 (by decide) (by decide)
  obtain ⟨Z,hz,hp,hf⟩ := counterexample hu hn
  exact hf (hg Z hz hp)

theorem no_regions : ¬ EverySize RegionTest := by
  apply mt _ no_atlases
  intro h k n hk hn
  obtain ⟨U,hu,hne,hg⟩ := h k n hk hn
  exact ⟨U,hu,hne,fun Z hz hp => (hg Z hz hp).atlases⟩

/-- All integer-size, generic-open and matrix quantifiers spelled out.
The predicate being refuted is the unoriented real-region part of A.1/P1. -/
theorem no_projective_recursion :
    ¬ ∀ k n : ℕ, 1 ≤ k → k + 4 ≤ n →
      ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) →
          Recursive (4 * k) (grass k) (tree Z) :=
  no_regions

/-- The rank-preserving map is defined on every nonnegative source plane.
Even the atlas-only test fails with the image specified as this range. -/
theorem no_projective_atlases :
    ¬ ∀ k n : ℕ, 1 ≤ k → ∀ hn : k + 4 ≤ n,
      ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, ∀ hp : (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det),
          Atlases (4 * k) (grass k) (Set.range (mapPlane (Z := Z) hn hp)) := by
  intro h
  apply no_atlases
  intro k n hk hn
  obtain ⟨U,hu,hne,hg⟩ := h k n hk hn
  refine ⟨U,hu,hne,fun Z hz hp => ?_⟩
  rw [AtlasTest,tree_range hn hp]
  exact hg Z hz hp

end Boundary.Projective
