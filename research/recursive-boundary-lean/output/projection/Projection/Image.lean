import Projection.Closure
import Projection.Formula

/-! The unconditional component selector for every positive external matrix. -/

noncomputable section

namespace Boundary.Pivot.Projection

open Boundary.Affine FourStep TauCeti

attribute [local irreducible] Positive Matrix.det normalized
set_option maxRecDepth 4096

theorem actual_image (M : Data) : IsSemialgebraic (region M) := by
  rw [region_projection]
  exact (formula_semialgebraic M).setOf_exists_sumElim

theorem actual_four {Z : Data} (hZ : Positive Z) :
    Selected (physicalWindow hZ) (region (normalized Z)) :=
  selected_of_semialgebraic (physical_orthant hZ) (actual_image _)

end Boundary.Pivot.Projection
