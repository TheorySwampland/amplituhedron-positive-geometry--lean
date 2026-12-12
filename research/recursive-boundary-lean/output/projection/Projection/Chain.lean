import Projection.Continuous
import Projection.Image

/-!
# The full affine chain on every positive matrix in size (4,10)

Remove the closure of the starting region from the four containments in
Traces. Supply every component by semialgebraic projection instead of assuming
the starting pair or any child satisfies P1.
-/

noncomputable section

namespace Boundary.Pivot.Projection

open Set Boundary.Affine FourStep

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

theorem chain_of_closed_image {W : Window Idx} {S : Set Coord}
    (h : Orthant W walls S) (hs : IsClosed S) (c : Selected W S) :
    Chain W S := by
  have t := real_traces h
  refine ⟨c.one,c.two,c.three,c.four,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hs.closure_eq] using t.one
  · simpa only [hs.closure_eq] using t.two
  · simpa only [hs.closure_eq] using t.three
  · simpa only [hs.closure_eq] using t.four
  · exact (realLocus_closed _).inter isClosed_closure
  · rw [Window.dim_exact, show third.card = 3 by decide]
    norm_num [Idx, Fintype.card_prod]
  · rw [Window.dim_exact, show walls.card = 4 by decide]
    norm_num [Idx, Fintype.card_prod]

theorem actual_chain {Z : Data} (hz : Positive Z) :
    Chain (physicalWindow hz) (region (normalized Z)) :=
  chain_of_closed_image (physical_orthant hz) (chart_closed hz) (actual_four hz)

end Boundary.Pivot.Projection
