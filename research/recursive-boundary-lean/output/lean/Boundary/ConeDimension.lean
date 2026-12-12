import Boundary.Cone
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Projective dimension by chains of irreducible closed sets

Every chain above a fixed nonempty closed irreducible set is seen in one
chart, since one point of the smallest set supplies a common pivot. This
gives the upper bound 16 for the whole Grassmannian. In the other direction
compactifying every affine prime gives the dimension lower bound on each
selected child. No general dimension theorem for open immersions is needed.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open MvPolynomial Set Boundary.Affine

/-- Dimension of a projective closed set by chains of its nonempty closed
irreducible subsets, with the empty set assigned bottom. -/
def projectiveDim (V : Set CFrame) : WithBot ℕ∞ :=
  Order.krullDim {W : Cone // W.val ⊆ V}

theorem projectiveDim_cone (W : Cone) :
    projectiveDim W.val = (Order.height W : WithBot ℕ∞) :=
  (Order.height_eq_krullDim_Iic W).symm

theorem compact_antitone : Antitone compact := by
  intro P Q h
  exact projClosure_min (image_mono (zeroLocus_anti_mono (show P.asIdeal ≤ Q.asIdeal from h)))

theorem compact_injective : Function.Injective compact := by
  intro P Q h
  apply PrimeSpectrum.ext
  rw [← compactify_chart_ideal P, ← compactify_chart_ideal Q]
  have he : compactify P = compactify Q := congrArg Subtype.val h
  rw [he]

theorem compact_strict : StrictAnti compact :=
  fun _ _ h => lt_of_le_of_ne (compact_antitone h.le) (compact_injective.ne h.ne')

theorem height_compact_lower (P : Variety Idx) : dim P ≤ Order.height (compact P) := by
  let f : (Variety Idx)ᵒᵈ → Cone := fun Q => compact (OrderDual.ofDual Q)
  have hs : StrictMono f := fun _ _ h => compact_strict h
  exact Order.height_le_height_apply_of_strictMono f hs (OrderDual.toDual P)

/-- An irreducible set meeting this chart is recovered from its chart prime. -/
def chartPrime (W : Cone) (h : (graph ⁻¹' W.val).Nonempty) : Variety Idx :=
  ⟨vanishingIdeal ℂ (graph ⁻¹' W.val), W.property.2.prime_chart W.property.1 h⟩

theorem compact_chartPrime (W : Cone) (h : (graph ⁻¹' W.val).Nonempty) :
    compact (chartPrime W h) = W := by
  let P := chartPrime W h
  have h₁ : graph ⁻¹' W.val ⊆ zeroLocus ℂ P.asIdeal :=
    zeroLocus_vanishingIdeal_le _
  have h₂ : graph '' zeroLocus ℂ P.asIdeal ⊆ W.val := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← W.property.1]
    intro d F hf hv
    have hp : aeval graphPoly F ∈ P.asIdeal :=
      vanishes_on_graph.mp (fun y hy => hv y (image_preimage_subset graph W.val hy))
    exact (eval_graph_pullback F x).symm.trans (hx _ hp)
  apply Subtype.ext
  refine Subset.antisymm ((projClosure_min h₂).trans W.property.1.le) ?_
  intro Y hy d F hf hv
  exact W.property.2.vanishes_of_chart W.property.1 h hf
    (fun Z hZ => hv Z (image_mono h₁ hZ)) Y hy

/-- A common chart for the *upper* order interval is enough. -/
theorem cone_coheight_le (W : Cone) : (Order.coheight W : WithBot ℕ∞) ≤ 16 := by
  obtain ⟨e,he⟩ := meets_some_chart W
  have hm (T : Ici W) : (graph ⁻¹' (switch e T.val).val).Nonempty :=
    he.mono (preimage_mono ((switch_strict e).monotone T.property))
  let f : Ici W → (Variety Idx)ᵒᵈ := fun T =>
    OrderDual.toDual (chartPrime (switch e T.val) (hm T))
  have hs : StrictMono f := by
    intro T U h
    change chartPrime (switch e U.val) (hm U) < chartPrime (switch e T.val) (hm T)
    have hlt : switch e T.val < switch e U.val := switch_strict e h
    refine lt_of_le_of_ne (vanishingIdeal_anti_mono (preimage_mono hlt.le)) ?_
    intro hh
    have hq := congrArg compact hh
    rw [compact_chartPrime, compact_chartPrime] at hq
    exact hlt.ne hq.symm
  rw [Order.coheight_eq_krullDim_Ici]
  refine (Order.krullDim_le_of_strictMono f hs).trans ?_
  rw [Order.krullDim_orderDual, ← ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field]
  norm_num [Nat.card_eq_fintype_card, Idx, Fintype.card_prod]

theorem cone_height_le (W : Cone) : (Order.height W : WithBot ℕ∞) ≤ 16 := by
  apply (Order.height_le_krullDim W).trans
  rw [Order.krullDim_eq_iSup_coheight]
  exact iSup_le cone_coheight_le

theorem grass_height (hd : dim (⟨⊥,Ideal.isPrime_bot⟩ : Variety Idx) = 16) :
    Order.height grass = 16 := by
  refine le_antisymm ?_ ?_
  · apply WithBot.coe_le_coe.mp
    simpa using cone_height_le grass
  · rw [← hd]
    exact (height_compact_lower _).trans (Order.height_mono
      (show compact (⟨⊥, Ideal.isPrime_bot⟩ : Variety Idx) ≤ grass from subset_univ _))

/-- A strict closed inclusion into the current projective parent, together
with the affine lower bound, fixes the projective dimension of the child. -/
theorem height_child {V : Cone} {P Q : Variety Idx} {n : ℕ}
    (hV : graph ⁻¹' V.val = zeroLocus ℂ P.asIdeal) (hp : P < Q)
    (hparent : Order.height V = (n : ℕ∞) + 1) (hchild : dim Q = n) :
    Order.height (compact Q) = n := by
  have hsub : graph '' zeroLocus ℂ Q.asIdeal ⊆ V.val := by
    rw [image_subset_iff,hV]
    exact zeroLocus_anti_mono hp.le
  have hlt : compact Q < V := by
    refine lt_of_le_of_ne ((projClosure_min hsub).trans V.property.1.le) ?_
    intro he
    have hq : compactify Q = V.val := congrArg Subtype.val he
    have hid := compactify_chart_ideal Q
    rw [hq,hV] at hid
    exact hp.ne (PrimeSpectrum.ext (by simpa using hid))
  refine le_antisymm ?_ (hchild.ge.trans (height_compact_lower Q))
  have hh := (Order.height_add_one_le hlt).trans hparent.le
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hh

end Boundary.Pivot.Plucker
