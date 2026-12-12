import Projection.Opposite

/-!
# Reversing the orientation reverses the canonical form

Induction applies to every selected component. Applying the involution
again carries the uniqueness test back to the original orientation.
-/

noncomputable section

namespace Boundary.Canonical

open Set Projective

variable {ι : Type} [Fintype ι] {d : ℕ} {normal : Bool}
  {X : Set (CLine ι)} {S M : Set (RLine ι)}

@[simp] theorem Oriented.reverse_reverse (o : Oriented d M) : o.reverse.reverse = o := by
  let _ := o.charts
  exact congrArg (fun l => Oriented.mk o.charts o.manifold o.embedded l)
    (TauCeti.Manifold.OrientationLift.neg_neg o.lift)

theorem SignedPoint.reverse {o : Oriented 0 (inside X S)} {ω : RationalForm 0 X}
    (h : SignedPoint o ω) : SignedPoint o.reverse (opposite ω) := by
  obtain ⟨x,a,rfl,hn,hs⟩ := h
  refine ⟨x,oppositeExpr a,rfl,hn.opposite,fun c u hu => ?_⟩
  obtain ⟨hd,he⟩ := hs c u hu
  exact ⟨hd,by rw [pointSign_reverse]; exact (a.val.opposite_pull _ _).trans (congrArg Neg.neg he)⟩

theorem Prescribed.reverse {P : Level ι d}
    (hr : ∀ Y T b η, P Y T b η → P Y T b.reverse (opposite η))
    {o : Oriented (d+1) (inside X S)} {ω : RationalForm (d+1) X}
    (h : Prescribed P o ω) : Prescribed P o.reverse (opposite ω) := by
  obtain ⟨a,rfl,hn,ho,hc⟩ := h
  refine ⟨oppositeExpr a,rfl,hn.opposite,ho.opposite,fun Y hd => ?_⟩
  obtain ⟨b,e,hi,hp,hs⟩ := hc Y hd
  exact ⟨b.reverse,oppositeExpr e,hi.reverse,hr _ _ _ _ hp,hs.opposite⟩

theorem IsCanonical.reverse {o : Oriented d (inside X S)} {ω : RationalForm d X}
    (h : IsCanonical normal d X S o ω) :
    IsCanonical normal d X S o.reverse (opposite ω) := by
  induction d generalizing X S with
  | zero => exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.reverse⟩
  | succ d ih =>
    have hr : ∀ Y T b η, IsCanonical normal d Y T b η →
        IsCanonical normal d Y T b.reverse (opposite η) := fun _ _ _ _ h' => ih h'
    refine ⟨h.1,Prescribed.reverse hr h.2.1,?_⟩
    intro η hη
    have hk := Prescribed.reverse hr hη
    rw [Oriented.reverse_reverse] at hk
    have he := h.2.2 _ hk
    exact (opposite_twice η).symm.trans (congrArg opposite he)

theorem IsCanonical.reversed_iff {o : Oriented d (inside X S)} {ω η : RationalForm d X}
    (h : IsCanonical normal d X S o ω) :
    IsCanonical normal d X S o.reverse η ↔ η = opposite ω :=
  ⟨fun k => k.unique h.reverse,fun he => he.symm ▸ h.reverse⟩

end Boundary.Canonical
