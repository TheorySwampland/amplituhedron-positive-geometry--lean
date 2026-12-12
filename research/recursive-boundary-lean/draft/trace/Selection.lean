import Boundary.Trace

/-!
# Selecting all four components using only finite signs

No closedness, smoothness, purity or manifold property of the real parent
regions is needed for this implication. The trace sets are defined by the
actual operation of A.1, regardless of the sign hypotheses.
-/

noncomputable section

namespace Boundary
open Set Boundary.Affine

theorem select_prime {ι : Type} {W : Window ι} {K J : Finset ι} [DecidableEq ι]
    {P : Variety ι} {S T : Set (Point ι)} {i : ι}
    (h : Orthant W K S) (step : Follows W K (closure S) J P T) (hi : i ∈ K) (hn : i ∉ J)
    (hs : FiniteSigns T) (ht : T ⊆ realLocus P)
    {n : ℕ} (hd : dim P = n) (he : dim (W.face (insert i J)) + 1 = n) :
    Component P T (W.face (insert i J)) := by
  have hb := h.with_closure.boundary_le step hi hn
  refine ⟨⟨⟨(W.face _).isPrime, hb⟩, ?_⟩, he.trans hd.symm⟩
  intro I hI hIQ
  by_contra hQI
  let R : Variety ι := ⟨I, hI.1⟩
  have hPR : P < R := (hs.boundary_strict ht).trans_le hI.2
  have hRQ : R < W.face (insert i J) := lt_of_le_not_ge hIQ hQI
  have hr : dim R < (n : ℕ∞) := Order.coheight_le_coe_iff.mp hd.le R hPR
  exact hr.not_ge (he.ge.trans (Order.coheight_add_one_le hRQ))

namespace FourStep

variable {W : Window Idx} {S : Set Coord}

structure Selected (W : Window Idx) (S : Set Coord) : Prop where
  one : Component (ambient Idx) S (W.face first)
  two : Component (W.face first) (S₁ W S) (W.face second)
  three : Component (W.face second) (S₂ W S) (W.face third)
  four : Component (W.face third) (S₃ W S) (W.face walls)

theorem ambient_dim : dim (ambient Idx) = 16 := by
  change Order.coheight (⊥ : PrimeSpectrum (MvPolynomial Idx ℂ)) = 16
  apply WithBot.coe_inj.mp
  rw [Order.coheight_bot_eq_krullDim, ← ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  norm_num [Nat.card_eq_fintype_card, Idx, Fintype.card_prod]

theorem select_four (h : Orthant W walls S)
    (s₀ : FiniteSigns S) (s₁ : FiniteSigns (S₁ W S)) (s₂ : FiniteSigns (S₂ W S))
    (s₃ : FiniteSigns (S₃ W S)) : Selected W S := by
  have t := real_traces h
  have h₁ : dim (W.face first) = 15 := by
    rw [Window.dim_exact, show first.card = 1 by decide]
    norm_num [Idx, Fintype.card_prod]
  have h₂ : dim (W.face second) = 14 := by
    rw [Window.dim_exact, show second.card = 2 by decide]
    norm_num [Idx, Fintype.card_prod]
  have h₃ : dim (W.face third) = 13 := by
    rw [Window.dim_exact, show third.card = 3 by decide]
    norm_num [Idx, Fintype.card_prod]
  have h₄ : dim (W.face walls) = 12 := by
    rw [Window.dim_exact, show walls.card = 4 by decide]
    norm_num [Idx, Fintype.card_prod]
  refine ⟨select_prime h h.start_in_closure (i := (0,3)) (by decide) (by decide) s₀
    (by rw [ambient_real]; exact subset_univ _) (n := 16) ambient_dim ?_,
    select_prime h t.one (i := (1,2)) (by decide) (by decide) s₁
      (fun _ hx => hx.1) (n := 15) h₁ ?_,
    select_prime h t.two (i := (2,3)) (by decide) (by decide) s₂
      (fun _ hx => hx.1) (n := 14) h₂ ?_,
    select_prime h t.three (i := (3,2)) (by decide) (by decide) s₃
      (fun _ hx => hx.1) (n := 13) h₃ ?_⟩
  · change dim (W.face first) + 1 = _
    rw [h₁]
    norm_num
  · change dim (W.face second) + 1 = _
    rw [h₂]
    norm_num
  · change dim (W.face third) + 1 = _
    rw [h₃]
    norm_num
  · change dim (W.face walls) + 1 = _
    rw [h₄]
    norm_num

end FourStep
end Boundary
