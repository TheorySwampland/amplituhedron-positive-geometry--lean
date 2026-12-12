import Projection.Universal.Failure
import Projection.Orient.Existence
import Projection.Form.Bijection
import Projection.Line.Interval
import Projection.Joint

/-!
# Atlas 6, final comparison entry

For every admissible size and positive input the initial geometry
admits an orientation. At (k,n) = (4,10), every positive input fails
the recursive atlas test, and separately the normality test. The
all-size quantifiers below use the actual images of subspaces and
the local oriented candidate, with the normality switch left explicit.

The shared Comparator does not supply a declaration for this problem.
-/

noncomputable section

namespace Boundary.Atlas

open Set Topology Filter Projective Canonical

attribute [local irreducible] Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

/-- In the given matrix space the positive cone is open, contains the
integer sample and meets every allowable generic set in a counterexample. -/
theorem generic_input :
    IsOpen {Z : Mat 10 8 ℝ | Positive Z} ∧ Positive sample ∧
      ∀ U : Set (Mat 10 8 ℝ), RealZariskiOpen U → U.Nonempty →
        ∃ Z ∈ U, Positive Z ∧ Boundary.Normal.Failure Z := by
  refine ⟨positive_isOpen,sample_positive,fun U hu hn => ?_⟩
  have h : ∀ᶠ Z in 𝓝 sample, Positive Z := positive_isOpen.mem_nhds sample_positive
  obtain ⟨Z,hZ,hp⟩ := hu.meets hn h
  exact ⟨Z,hZ,hp,Universal.failure hp⟩

/-- No initial condition used here is lost by taking the full image. -/
theorem initial (k n : ℕ) (hk : 1 ≤ k) (hn : k+4 ≤ n)
    (Z : Mat n (k+4) ℝ) (hp : ∀ s : Fin (k+4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) :
    let X := Set.range (pluckerPoint (K := ℂ) (k := k))
    let S := pluckerPoint '' Set.range (project (Z := Z) hn hp)
    (∀ W : nonnegative k n, (project (Z := Z) hn hp W).toSubmodule =
      W.val.toSubmodule.map Z.vecMulLinear) ∧
      S = tree Z ∧ Geometry true (4*k) X S ∧ Nonempty (Oriented (4*k) (inside X S)) :=
  ⟨project_submodule hn hp,projected_set hn hp,Orient.every_oriented k n hk hn Z hp⟩

/-- Test every possible orientation and every rational form on the
actual image. Failure of A.1 and of ordinary normality are separate. -/
theorem on_positive (Z : Mat 10 8 ℝ)
    (hp : ∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) :
    let X := Set.range (pluckerPoint (K := ℂ) (k := 4))
    let S := pluckerPoint '' Set.range (project (Z := Z) (k := 4) (by decide) hp)
    Geometry true 16 X S ∧ Nonempty (Oriented 16 (inside X S)) ∧
      ¬ Atlases 16 X S ∧ ¬ Recursive 16 X S ∧ ¬ Boundary.Normal.AllNormal 16 X S ∧
      ∀ (normal : Bool) (o : Oriented 16 (inside X S)) (η : RationalForm 16 X),
        ¬ IsCanonical normal 16 X S o η := by
  dsimp only
  rw [complex_grass,projected_set (k := 4) (Z := Z) (by decide) hp]
  obtain ⟨hn,ha,hr,hf⟩ := Universal.all_fail Z hp
  exact ⟨initial_geometry true (by decide) (by decide) hp,
    (Orient.tree_oriented (by decide) (by decide) hp).nonempty,ha,hr,hn,
    fun b o η h => hf b ⟨o,η,h⟩⟩

/-- The full real-interior requirement alone already fails with
the original generic quantifiers. -/
theorem no_atlas_family :
    ¬ ∀ k n : ℕ, 1 ≤ k → ∀ hn : k+4 ≤ n,
      ∃ U : Set (Mat n (k+4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, ∀ hp : (∀ s : Fin (k+4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det),
          Atlases (4*k) (Set.range (pluckerPoint (K := ℂ) (k := k)))
            (pluckerPoint '' Set.range (project (Z := Z) hn hp)) := by
  intro h
  obtain ⟨U,hu,hn,hg⟩ := h 4 10 (by decide) (by decide)
  obtain ⟨Z,hz,hp,_⟩ := generic_input.2.2 U hu hn
  exact (on_positive Z hp).2.2.1 (hg Z hz hp)

/-- The full local candidate includes the prescribed rational top form
and its uniqueness for the selected orientation. -/
theorem no_oriented_family (normal : Bool) :
    ¬ ∀ k n : ℕ, 1 ≤ k → ∀ hn : k+4 ≤ n,
      ∃ U : Set (Mat n (k+4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, ∀ hp : (∀ s : Fin (k+4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det),
          let X := Set.range (pluckerPoint (K := ℂ) (k := k))
          let S := pluckerPoint '' Set.range (project (Z := Z) hn hp)
          ∃ (o : Oriented (4*k) (inside X S)) (η : RationalForm (4*k) X),
            IsCanonical normal (4*k) X S o η := by
  intro h
  apply no_atlas_family
  intro k n hk hn
  obtain ⟨U,hu,hne,hg⟩ := h k n hk hn
  refine ⟨U,hu,hne,fun Z hz hp => ?_⟩
  exact (PositiveGeometry.recursive (normal := normal) (hg Z hz hp)).atlases

end Boundary.Atlas
