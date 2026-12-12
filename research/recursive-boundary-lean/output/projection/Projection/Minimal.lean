import Projection.Four

/-!
# A minimal consequence of A.1 at depth four

There are no semialgebraicity, density, normality, residue or orientation
fields in this predicate. It tests just the atlas at the end of each
four-step chain of actual projective divisors.
-/

noncomputable section

namespace Boundary.ABL

open Set Filter Topology Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det
set_option maxRecDepth 4096

def ManifoldAtFour (Z : Data) : Prop :=
  ∀ X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄,
    Step 15 grass (tree Z) X₁ S₁ →
    Step 14 X₁ S₁ X₂ S₂ → Step 13 X₂ S₂ X₃ S₃ → Step 12 X₃ S₃ X₄ S₄ →
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 12)) (inside (real X₄) S₄))

theorem Recursive.manifold_at_four {Z : Data}
    (h : Recursive 16 grass (tree Z)) : ManifoldAtFour Z := by
  intro _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
  exact (h₄.propagate (h₃.propagate (h₂.propagate (h₁.propagate h)))).1.atlas

theorem FourCuts.not_manifold {Z : Data} (h : FourCuts Z) : ¬ ManifoldAtFour Z := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,ho⟩ := h
  exact fun g => ho.no_atlas (g _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄)

theorem no_open_at_four :
    ¬ ∃ U : Set (Mat 10 8 ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) →
          ManifoldAtFour Z := by
  rintro ⟨U,hu,hn,h⟩
  obtain ⟨Z,hz,hp,hf⟩ := four_in_every_open hu hn
  exact hf.not_manifold (h Z hz hp)

theorem transfer_at_four {G : ∀ k n : ℕ, Mat n (k + 4) ℝ → Prop}
    (hi : ∀ Z : Data, Positive Z → G 4 10 Z → ManifoldAtFour Z) :
    ¬ EverySize G := by
  intro h
  obtain ⟨U,hu,hn,hg⟩ := h 4 10 (by decide) (by decide)
  exact no_open_at_four ⟨U,hu,hn,fun Z hz hp => hi Z hp (hg Z hz hp)⟩

end Boundary.ABL
