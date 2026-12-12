import Projection.Geometry

/-!
# Uniqueness for fixed orientation and the actual boundary poles

There is only one rational form for the chosen orientation, including at a
signed point. For every child the pole is nonremovable along a dense open.
The parent form and its expression are common to every child.
-/

noncomputable section

namespace Boundary.Canonical

open Set Projective

variable {ι : Type} [Fintype ι] {d : ℕ} {normal : Bool}
  {X Y : Set (CLine ι)} {S : Set (RLine ι)}

omit [Fintype ι] in
theorem inside_mem (x : inside X S) : inclusion x.val ∈ X := by
  obtain ⟨_,a,_,rfl⟩ := x
  exact a.property

theorem SignedPoint.unique {o : Oriented 0 (inside X S)} {ω η : RationalForm 0 X}
    (hX : X.Subsingleton) (h : SignedPoint o ω) (k : SignedPoint o η) : ω = η := by
  obtain ⟨x,a,rfl,_,ha⟩ := h
  obtain ⟨y,b,rfl,_,hb⟩ := k
  have he : x = y := Subtype.ext (inclusion_injective (hX (inside_mem x) (inside_mem y)))
  apply (form_eq_iff a b).mpr
  refine ⟨_,a.property.1.inter b.property.1,fun _ hx => ⟨hx.1.2,hx.2.2⟩,?_⟩
  intro c u hu _
  rw [(ha c u hu).2,(hb c u hu).2,he]

theorem IsCanonical.unique {o : Oriented d (inside X S)} {ω η : RationalForm d X}
    (h : IsCanonical normal d X S o ω) (k : IsCanonical normal d X S o η) : ω = η := by
  cases d with
  | zero => exact SignedPoint.unique h.2.1 h.2.2.2 k.2.2.2
  | succ => exact (h.2.2 η k.2.1).symm

theorem IsCanonical.unique_prescribed {o : Oriented (d+1) (inside X S)}
    {ω : RationalForm (d+1) X} (h : IsCanonical normal (d+1) X S o ω) :
    ∃! η, Prescribed (IsCanonical normal d) o η :=
  ⟨ω,h.2.1,h.2.2⟩

theorem IsCanonical.poles {o : Oriented (d+1) (inside X S)}
    {ω : RationalForm (d+1) X} (h : IsCanonical normal (d+1) X S o ω) :
    ∃ a : Expression (d+1) X, form a = ω ∧ a.val.NonzeroOn X ∧ NoOtherPoles a.val X S ∧
      ∀ Y, divisor X S Y d →
        ∃ D, DenseOpen Y D ∧ D.Nonempty ∧
          ∀ p ∈ D, Smooth (d+1) X p ∧ Smooth d Y p ∧ ¬ RegularAt a.val X p := by
  obtain ⟨a,he,hn,ho,hb⟩ := h.2.1
  refine ⟨a,he,hn,ho,fun Y hd => ?_⟩
  obtain ⟨_,_,_,_,hr⟩ := hb Y hd
  obtain ⟨D,hu,hD,hs⟩ := hr.genuine a.property
  exact ⟨D,hu,hD,fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.1⟩⟩

theorem IsCanonical.terminal {o : Oriented 0 (inside X S)} {ω : RationalForm 0 X}
    (h : IsCanonical normal 0 X S o ω) :
    ∃ (x : inside X S) (a : Expression 0 X), form a = ω ∧
      (pointSign o x = 1 ∨ pointSign o x = -1) ∧
      ∀ (c : HolChart 0 X) (u : Parameter ℂ 0), u ∈ c.chart.target →
        c.point u ∈ a.val.domain ∧ a.val.pull c.point u = pointSign o x := by
  obtain ⟨x,a,he,_,ha⟩ := h.2.2.2
  exact ⟨x,a,he,pointSign_cases o x,ha⟩

end Boundary.Canonical
