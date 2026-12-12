import Boundary.Orthant
import Boundary.Chart

/-!
# Four actual A.1 steps in a sixteen-dimensional affine chart

The coordinate numbers are zero-based. We open the right side of the
first leaf, the left side of the second, and then repeat on leaves three
and four. Every child is selected from the complex closure of its parent's
*real* boundary. Success of the full recursion is not assumed for the child.
-/

noncomputable section

namespace Boundary

open Boundary.Affine

namespace FourStep

def first : Finset Idx := insert (0, 3) ∅
def second : Finset Idx := insert (1, 2) first
def third : Finset Idx := insert (2, 3) second
def walls : Finset Idx := insert (3, 2) third

variable (W : Window Idx) (S : Set Coord)

def S₁ : Set Coord := induced (ambient Idx) S (W.face first)
def S₂ : Set Coord := induced (W.face first) (S₁ W S) (W.face second)
def S₃ : Set Coord := induced (W.face second) (S₂ W S) (W.face third)
def S₄ : Set Coord := induced (W.face third) (S₃ W S) (W.face walls)

/-- Retain both the primes and the exact real regions, including the inclusion
of all the closed local faces. -/
structure Chain : Prop where
  firstComponent : Component (ambient Idx) S (W.face first)
  secondComponent : Component (W.face first) (S₁ W S) (W.face second)
  thirdComponent : Component (W.face second) (S₂ W S) (W.face third)
  fourthComponent : Component (W.face third) (S₃ W S) (W.face walls)
  firstPatch : Follows W walls S first (W.face first) (S₁ W S)
  secondPatch : Follows W walls S second (W.face second) (S₂ W S)
  thirdPatch : Follows W walls S third (W.face third) (S₃ W S)
  fourthPatch : Follows W walls S walls (W.face walls) (S₄ W S)
  thirdClosed : IsClosed (S₃ W S)
  thirdDimension : dim (W.face third) = 13
  fourthDimension : dim (W.face walls) = 12

variable {W S}

private theorem card_index : Fintype.card Idx = 16 := by
  norm_num [Idx, Fintype.card_prod]

/-- The hypotheses are needed only at the first four parents. -/
theorem chain_of_parents (h : Orthant W walls S)
    (r₀ : RegularRegion (ambient Idx) S 16)
    (r₁ : RegularRegion (W.face first) (S₁ W S) 15)
    (r₂ : RegularRegion (W.face second) (S₂ W S) 14)
    (r₃ : RegularRegion (W.face third) (S₃ W S) 13) :
    Chain W S := by
  have f₀ := h.initial
  have f₁ : Follows W walls S first (W.face first) (S₁ W S) :=
    h.advance f₀ (i := (0, 3)) (by decide) (by decide) r₀.closed
  have f₂ : Follows W walls S second (W.face second) (S₂ W S) :=
    h.advance f₁ (i := (1, 2)) (by decide) (by decide) r₁.closed
  have f₃ : Follows W walls S third (W.face third) (S₃ W S) :=
    h.advance f₂ (i := (2, 3)) (by decide) (by decide) r₂.closed
  have f₄ : Follows W walls S walls (W.face walls) (S₄ W S) :=
    h.advance f₃ (i := (3, 2)) (by decide) (by decide) r₃.closed
  have c₄ : Component (W.face third) (S₃ W S) (W.face walls) :=
    h.component f₃ (i := (3, 2)) (by decide) (by decide) (n := 12) r₃
      (by rw [card_index]; decide)
  have hd : dim (W.face third) = 13 := r₃.dimension
  refine ⟨h.component f₀ (i := (0, 3)) (by decide) (by decide) (n := 15) r₀
      (by rw [card_index]; decide),
    h.component f₁ (i := (1, 2)) (by decide) (by decide) (n := 14) r₁
      (by rw [card_index]; decide),
    h.component f₂ (i := (2, 3)) (by decide) (by decide) (n := 13) r₂
      (by rw [card_index]; decide),
    c₄, f₁, f₂, f₃, f₄, r₃.closed, hd, ?_⟩
  rw [W.dim_exact, card_index]
  norm_num [show walls.card = 4 by decide]

/-- Version with the P1 implications as the only input about descendants. -/
theorem descend_four (h : Orthant W walls S) (r₀ : Required 16 (ambient Idx) S) :
    Chain W S ∧ Required 12 (W.face walls) (S₄ W S) := by
  have f₀ := h.initial
  have r₁ : Required 15 (W.face first) (S₁ W S) :=
    r₀.descend (n := 15) (h.component f₀ (i := (0, 3)) (by decide) (by decide)
      (n := 15) r₀.region (by rw [card_index]; decide))
  have f₁ : Follows W walls S first (W.face first) (S₁ W S) :=
    h.advance f₀ (i := (0, 3)) (by decide) (by decide) r₀.region.closed
  have r₂ : Required 14 (W.face second) (S₂ W S) :=
    r₁.descend (n := 14) (h.component f₁ (i := (1, 2)) (by decide) (by decide)
      (n := 14) r₁.region (by rw [card_index]; decide))
  have f₂ : Follows W walls S second (W.face second) (S₂ W S) :=
    h.advance f₁ (i := (1, 2)) (by decide) (by decide) r₁.region.closed
  have r₃ : Required 13 (W.face third) (S₃ W S) :=
    r₂.descend (n := 13) (h.component f₂ (i := (2, 3)) (by decide) (by decide)
      (n := 13) r₂.region (by rw [card_index]; decide))
  have chain := chain_of_parents h r₀.region r₁.region r₂.region r₃.region
  exact ⟨chain, r₃.descend (n := 12) chain.fourthComponent⟩

end FourStep
end Boundary
