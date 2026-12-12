import Boundary.BasisTransport

/-!
# Open family of counterexamples in the original projective coordinates

External data only occur inside the row-space image. The ambient complex
space, its real part and all operations on them have fixed coordinates.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Set Filter Topology

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

theorem standard_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ StandardTest Z :=
  global_near.mono fun _ h => ⟨h.1,fun g => h.2 (g.toGlobal h.1)⟩

theorem standard_open_family :
    ∃ U : Set Data, IsOpen U ∧ sample ∈ U ∧ ∀ Z ∈ U, Positive Z ∧ ¬ StandardTest Z := by
  obtain ⟨U,hU,ho,hs⟩ := eventually_nhds_iff.mp standard_near
  exact ⟨U,ho,hs,hU⟩

theorem standard_counterexample {U : Set Data} (hu : RealZariskiOpen U) (hne : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ ¬ StandardTest Z :=
  hu.meets hne standard_near

theorem standard_failure : ¬ GenericPositive StandardTest := by
  rintro ⟨U,hu,hne,h⟩
  obtain ⟨Z,hz,hp,hf⟩ := standard_counterexample hu hne
  exact hf (h Z hz hp)

theorem standard_transfer {G : ∀ k n : ℕ, Mat n (k+4) ℝ → Prop}
    (hi : ∀ Z : Data, Positive Z → G 4 10 Z → StandardTest Z) : ¬ EverySize G :=
  global_transfer fun Z hZ hg => (hi Z hZ hg).toGlobal hZ

end Boundary.Pivot.Plucker
