import Boundary.Defect
import Boundary.AtlasChart

/-!
# Failure of the necessary recursion

The conclusion tests the original matrix quantifiers against the affine
consequences of A.1 and P1. The argument never invokes normality, a residue
convention, a putative canonical form, or a change to the real locus.
-/

noncomputable section

namespace Boundary

open Set Filter Topology Boundary.Affine

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

theorem necessary_in_chart {Z : Data} (hZ : Positive Z)
    (h : Necessary 4 10 Z) :
    Required 16 (ambient Idx) (Pivot.region (normalized Z)) := by
  have hi : chartImage (k := 4) Z (headBlock (n := 8) Z) positions1278 =
      Pivot.region (normalized Z) := Set.ext fun x => chartImage_1278 hZ x
  rw [← hi]
  exact h (headBlock Z) (headBlock_pos (n := 8) hZ).ne' positions1278

/-- Failure holds in a neighborhood in the full original space of 80 entries. -/
theorem eventually_not_necessary :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ Necessary 4 10 Z := by
  filter_upwards [eventually_bothData] with Z h
  exact ⟨h.1, fun hN => Pivot.recursion_fails h.1 h.2.1 h.2.2 (necessary_in_chart h.1 hN)⟩

theorem open_counterexample :
    ∃ V : Set Data, IsOpen V ∧ sample ∈ V ∧ ∀ Z ∈ V, Positive Z ∧ ¬ Necessary 4 10 Z := by
  obtain ⟨V, hV, ho, hs⟩ := eventually_nhds_iff.mp eventually_not_necessary
  exact ⟨V, ho, hs, hV⟩

/-- Every proposed exceptional algebraic set misses positive counterexamples. -/
theorem counterexample_in_every_open {U : Set Data}
    (hU : RealZariskiOpen U) (hn : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ ¬ Necessary 4 10 Z :=
  hU.meets hn eventually_not_necessary

/-- No choice of real Zariski open works even for the fixed pair (4,10). -/
theorem fixed_failure : ¬ GenericPositive (Necessary 4 10) := by
  rintro ⟨U, ho, hn, h⟩
  obtain ⟨Z, hz, hp, hf⟩ := counterexample_in_every_open ho hn
  exact hf (h Z hz hp)

/-- Unconditional negative answer to the necessary-condition statement. -/
theorem generic_failure : ¬ GenericRecursion :=
  fun h => fixed_failure (h 4 10 (by decide) (by decide))

/-- Transfer to any complete formulation admitting the required chart restriction.
The premise is explicit. No predicate for positive geometry is postulated. -/
theorem transfer {P : ∀ k n : ℕ, Mat n (k + 4) ℝ → Prop}
    (himp : ∀ k n, 1 ≤ k → k + 4 ≤ n →
      ∀ Z : Mat n (k + 4) ℝ, Positive Z → P k n Z → Necessary k n Z) :
    ¬ EverySize P :=
  fun h => generic_failure (GenericRecursion.of_everySize h himp)

end Boundary
