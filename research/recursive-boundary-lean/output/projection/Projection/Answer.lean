import Projection.AllSizes
import Projection.Uniqueness

/-!
# Atlas 6 with the coordinate formulation of the oriented canonical-form axioms

This local statement is for mathematical comparison with the source. It is
independent of the shared Comparator. Both normality conventions give the
same negative answer already at the real manifold requirement.
-/

noncomputable section

namespace Boundary.Canonical

open Set Filter Topology Projective

attribute [local irreducible] Matrix.det
set_option maxRecDepth 4096

def Assertion (normal : Bool) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k + 4 ≤ n →
    ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
      ∀ Z ∈ U, (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) →
        PositiveGeometry normal (4 * k) (grass k) (tree Z)

theorem necessary {normal : Bool} (h : Assertion normal) : EverySize AtlasTest := by
  intro k n hk hn
  obtain ⟨U,hu,hne,hg⟩ := h k n hk hn
  exact ⟨U,hu,hne,fun Z hz hp => (hg Z hz hp).recursive.atlases⟩

theorem open_failure :
    ∃ V : Set (Mat 10 8 ℝ), IsOpen V ∧ sample ∈ V ∧
      ∀ Z ∈ V, Positive Z ∧
        ∀ normal : Bool, ¬ PositiveGeometry normal 16 (grass 4) (tree Z) := by
  obtain ⟨V,hv,hs,h⟩ := open_counterexamples
  refine ⟨V,hv,hs,fun Z hz => ?_⟩
  obtain ⟨hp,hf⟩ := h Z hz
  exact ⟨hp,fun _ g => hf g.recursive.atlases⟩

theorem in_every_open {U : Set (Mat 10 8 ℝ)} (hu : RealZariskiOpen U) (hn : U.Nonempty) :
    ∃ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) ∧
      ∀ normal : Bool, ¬ PositiveGeometry normal 16 (grass 4) (tree Z) := by
  obtain ⟨Z,hz,hp,hf⟩ := Projective.counterexample hu hn
  exact ⟨Z,hz,hp,fun _ g => hf g.recursive.atlases⟩

theorem failure (normal : Bool) : ¬ Assertion normal := fun h => no_atlases (necessary h)

theorem with_normality : ¬ Assertion true := failure true

theorem without_normality : ¬ Assertion false := failure false

/-- The explicit statement quantifies over the orientation on the whole
interior and over rational top forms on the complex Grassmannian. -/
theorem no_canonical_family (normal : Bool) :
    ¬ ∀ k n : ℕ, 1 ≤ k → k + 4 ≤ n →
      ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) →
          ∃ (o : Oriented (4 * k) (inside (grass k) (tree Z)))
            (ω : RationalForm (4 * k) (grass k)), IsCanonical normal (4 * k) (grass k) (tree Z) o ω :=
  failure normal

/-- The same quantifiers with the real set defined by a map on subspaces. -/
theorem no_family_of_ranges (normal : Bool) :
    ¬ ∀ k n : ℕ, 1 ≤ k → ∀ hn : k + 4 ≤ n,
      ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, ∀ hp : (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det),
          PositiveGeometry normal (4 * k) (grass k) (Set.range (mapPlane (Z := Z) hn hp)) := by
  intro h
  apply no_projective_atlases
  intro k n hk hn
  obtain ⟨U,hu,hne,hg⟩ := h k n hk hn
  exact ⟨U,hu,hne,fun Z hz hp => (hg Z hz hp).recursive.atlases⟩

end Boundary.Canonical
