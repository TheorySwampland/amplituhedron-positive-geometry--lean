import Boundary.Chart
import Boundary.Transversal

/-! # Cubic conditions on the actual real locus in the pivot chart -/

noncomputable section

open Filter Topology Boundary.Affine

namespace Boundary

open Transversal (MinorsVanish system third fourth Valid)

variable {Q : Variety Idx} {p : Coord} {u v : Reach.Leaf}

/-- Rank constraints for both top rows in the four-dimensional quotient. -/
def rowEquations (u v : Reach.Leaf) (y : Coord) : Prop :=
  ∀ i, MinorsVanish (system (third (bottomExt y)) (fourth (bottomExt y) u v) (topRow y i))

theorem central_of_rowEquations {y : Coord}
    (hv : Valid (bottomExt y) u v) (hr : rowEquations u v y) : central y :=
  fun i ↦ hv.rigid (hr i)

/-- The only openness used here is that of the two graph pivots and the
strict discriminant condition. The rank equations on the component are
a separate algebraic input. -/
theorem eventually_central_of_rowEquations
    (hv : Valid (bottomExt p) u v)
    (hr : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → rowEquations u v y) :
    ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → central y := by
  have hvalid : ∀ᶠ y in 𝓝 p, Valid (bottomExt y) u v :=
    Transversal.Valid.eventually (p := p) (E := bottomExt) (u := fun _ ↦ u) (v := fun _ ↦ v) hv
      continuous_bottomExt.continuousAt continuousAt_const continuousAt_const
  filter_upwards [hvalid, hr] with y hy hyr hQ
  exact central_of_rowEquations hy (hyr hQ)

end Boundary
