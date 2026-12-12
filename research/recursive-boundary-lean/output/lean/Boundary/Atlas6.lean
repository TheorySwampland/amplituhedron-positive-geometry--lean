import Boundary.A1
import Boundary.Standard

/-!
# Atlas 6 at the offending size (4,10)

All coordinates here are the original real coordinates. The counterexample
is to the A.1 region and P1 recursion required in the question. It rules
out any completion of this condition by orientations and a canonical form.
There is no assumption of normality.
-/

noncomputable section

namespace Boundary.ABL

open Set Filter Topology Pivot Pivot.Plucker

attribute [local irreducible] Positive Matrix.det Matrix.inv
set_option maxRecDepth 4096

/-- The complete row-space image of all nonnegative rank-four frames. -/
def tree (Z : Mat 10 8 ℝ) : Set Plane :=
  {Y | ∃ C : Mat 4 10 ℝ,
    (∀ s : Fin 4 → Fin 10, StrictMono s → 0 ≤ (C.submatrix id s).det) ∧
    Module.finrank ℝ (rowSpace C) = 4 ∧ rowSpace (C * Z) = Y.space}

theorem tree_eq (Z : Data) : tree Z = amplituhedron Z := by
  ext Y
  simp only [tree,amplituhedron,Set.mem_setOf_eq,sourceFrame_iff_finrank,Nonnegative,spanRows,rowSpace,and_assoc]
  rfl

/-- Necessary region conditions at all recursion depths, for the original
fixed Grassmannian. -/
def RegionTest (Z : Data) : Prop := Recursive 16 grass (tree Z)

theorem RegionTest.toStandard {Z : Data} (h : RegionTest Z) : StandardTest Z := by
  rw [RegionTest,tree_eq] at h
  exact h.forget

theorem near_sample :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ Recursive 16 grass (tree Z) :=
  standard_near.mono fun _ h => ⟨h.1,fun g => h.2 (RegionTest.toStandard g)⟩

theorem sample_fails : Positive sample ∧ ¬ Recursive 16 grass (tree sample) :=
  near_sample.self_of_nhds

/-- A full eighty-dimensional neighborhood, before applying any quotient or
change of basis to the external data. -/
theorem open_family :
    ∃ V : Set (Mat 10 8 ℝ), IsOpen V ∧ sample ∈ V ∧
      ∀ Z ∈ V, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) ∧
        ¬ Recursive 16 grass (tree Z) := by
  obtain ⟨V,hV,ho,hs⟩ := eventually_nhds_iff.mp near_sample
  unfold Positive at hV
  exact ⟨V,ho,hs,hV⟩

/-- Every proposed nonempty real Zariski open contains a positive matrix
violating the literal interior and boundary-pair recursion. -/
theorem counterexample (U : Set (Mat 10 8 ℝ)) (hu : RealZariskiOpen U) (hn : U.Nonempty) :
    ∃ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) ∧
      ¬ Recursive 16 grass (tree Z) := by
  have h := hu.meets hn near_sample
  unfold Positive at h
  exact h

/-- A direct negative statement about the required open set. -/
theorem no_generic_open :
    ¬ ∃ U : Set (Mat 10 8 ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) →
          Recursive 16 grass (tree Z) := by
  rintro ⟨U,hu,hn,h⟩
  obtain ⟨Z,hZ,hp,hf⟩ := counterexample U hu hn
  exact hf (h Z hZ hp)

/-- Explicit interface to any further formalization of the complete statement.
Only a comparison at the displayed size on positive data is needed. -/
theorem transfer {G : ∀ k n : ℕ, Mat n (k + 4) ℝ → Prop}
    (hi : ∀ Z : Data, Positive Z → G 4 10 Z → Recursive 16 grass (tree Z)) :
    ¬ EverySize G :=
  standard_transfer fun Z hp hg => RegionTest.toStandard (hi Z hp hg)

end Boundary.ABL
