import Projection.Finite
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Semialgebraicity of the actual iterated A.1 traces

The closure operations below are the ordinary Euclidean closures.
The component selection uses no regularity of the real manifolds.
-/

noncomputable section

namespace Boundary.Affine
open Set TauCeti

variable {ι : Type} [Finite ι]

theorem semialgebraic_ri {A S : Set (Point ι)}
    (ha : IsSemialgebraic A) (hs : IsSemialgebraic S) : IsSemialgebraic (ri A S) := by
  rw [ri_as_difference]
  exact ha.sdiff (ha.sdiff hs).closure

theorem semialgebraic_induced (P Q : Variety ι) {S : Set (Point ι)}
    (hs : IsSemialgebraic S) : IsSemialgebraic (induced P S Q) := by
  have hp := semialgebraic_realLocus P
  have hq := semialgebraic_realLocus Q
  exact hq.inter (semialgebraic_ri hq (hq.inter (hs.sdiff (semialgebraic_ri hp hs)))).closure

theorem selected_of_semialgebraic {W : Window Idx} {S : Set Coord}
    (h : Orthant W FourStep.walls S) (hs : IsSemialgebraic S) :
    FourStep.Selected W S := by
  have h₁ : IsSemialgebraic (FourStep.S₁ W S) := semialgebraic_induced _ _ hs
  have h₂ : IsSemialgebraic (FourStep.S₂ W S) := semialgebraic_induced _ _ h₁
  have h₃ : IsSemialgebraic (FourStep.S₃ W S) := semialgebraic_induced _ _ h₂
  exact FourStep.select_four h (finiteSigns_of_semialgebraic hs)
    (finiteSigns_of_semialgebraic h₁) (finiteSigns_of_semialgebraic h₂)
    (finiteSigns_of_semialgebraic h₃)

end Boundary.Affine
