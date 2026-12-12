import Boundary.TreeMap
import Boundary.Atlas6

/-!
# Statement with a total map on nonnegative source subspaces

The real region in this statement is a function range on submodules.
The proof of positive maximal minors is used to define the map at every
source point. It is not used to filter the region afterwards.
-/

noncomputable section

namespace Boundary.ABL

open Pivot Pivot.Plucker Set

attribute [local irreducible] Matrix.det

theorem tree_range {Z : Data} (hp : Positive Z) :
    tree Z = Set.range (treeMap hp) := (tree_eq Z).trans (amplituhedron_range hp)

/-- A formulation in which source points and target points are both planes. -/
theorem no_open_for_range :
    ¬ ∃ U : Set (Mat 10 8 ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, ∀ hp : (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det),
          Recursive 16 grass (Set.range (treeMap (Z := Z) hp)) := by
  rintro ⟨U,hu,hn,h⟩
  obtain ⟨Z,hz,hp,hf⟩ := counterexample U hu hn
  rw [tree_range (Z := Z) hp] at hf
  exact hf (h Z hz hp)

end Boundary.ABL
