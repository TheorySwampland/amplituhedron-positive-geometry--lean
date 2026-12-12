import Projection.Residue

/-!
# A projective coordinate formulation of ABL §2.1 and Appendix A

Normality is a separate switch applied at every dimension. The orientation
and the rational form are arguments of the recursion, so uniqueness concerns
the form for a fixed orientation. Every divisor is selected from the actual
real boundary. Its assigned real region is determined by A.1 before the
existence of its oriented canonical form is tested.
-/

noncomputable section

namespace Boundary.Canonical

open Set Projective

variable {ι : Type} [Fintype ι]

/-- The algebraic and real conditions. An oriented structure on the
whole interior is supplied separately, without assuming a second atlas. -/
structure Geometry (normal : Bool) (d : ℕ) (X : Set (CLine ι)) (S : Set (RLine ι)) : Prop where
  equations : definedOverReal X
  irreducible : @IsIrreducible _ (zariski ι) X
  dimension : @topologicalKrullDim X (TopologicalSpace.induced (Subtype.val : X → CLine ι) (zariski ι)) = d
  nonempty : S.Nonempty
  subset : S ⊆ real X
  closed : IsClosed S
  semialgebraic : signs S
  dense : regularize X S = S
  normality : normal = true → Normal X

variable {normal : Bool} {d : ℕ} {X Y : Set (CLine ι)} {S : Set (RLine ι)}

theorem Geometry.region (h : Geometry normal d X S) (o : Oriented d (inside X S)) :
    Region d X S :=
  ⟨h.equations,h.irreducible,h.dimension,h.nonempty,h.subset,h.closed,
    h.semialgebraic,h.dense,o.atlas⟩

abbrev Expression (d : ℕ) (X : Set (CLine ι)) := {ω : TopForm ι d // ω.RationalOn X}

def form (a : Expression d X) : RationalForm d X := Quotient.mk _ a

theorem form_eq_iff (a b : Expression d X) : form a = form b ↔ a.val.Same b.val X :=
  Quotient.eq

/-- The oriented zero-form must have the signed value on the unique point. -/
def SignedPoint (o : Oriented 0 (inside X S)) (ω : RationalForm 0 X) : Prop :=
  ∃ (x : inside X S) (a : Expression 0 X), form a = ω ∧ a.val.NonzeroOn X ∧
    ∀ (c : HolChart 0 X) (u : Parameter ℂ 0), u ∈ c.chart.target →
      c.point u ∈ a.val.domain ∧ a.val.pull c.point u = pointSign o x

/-- A predicate at a fixed dimension with the orientation and the
candidate form retained. It is instantiated by structural recursion below. -/
abbrev Level (ι : Type) [Fintype ι] (d : ℕ) :=
  (X : Set (CLine ι)) → (S : Set (RLine ι)) →
    Oriented d (inside X S) → RationalForm d X → Prop

/-- P1 and the pole and residue requirements of P2. A representative of the
parent works on all divisors. At each divisor a representative of the
child form is compared with its residue. -/
def Prescribed (previous : Level ι d) (o : Oriented (d+1) (inside X S))
    (ω : RationalForm (d+1) X) : Prop :=
  ∃ a : Expression (d+1) X, form a = ω ∧ a.val.NonzeroOn X ∧ NoOtherPoles a.val X S ∧
    ∀ Y, divisor X S Y d →
      ∃ (b : Oriented d (inside Y (piece X S Y))) (e : Expression d Y),
        Induced o b ∧ previous Y (piece X S Y) b (form e) ∧ Residue a.val e.val X Y

/-- Keep the given orientation fixed throughout the uniqueness comparison.
The quantified objects are rational forms, modulo equality on a dense open. -/
def UniqueAt {A : Type} (P : A → Prop) (a : A) : Prop := P a ∧ ∀ b, P b → b = a

def IsCanonical (normal : Bool) : (d : ℕ) → Level ι d
  | 0 => fun X S o ω =>
      Geometry normal 0 X S ∧ X.Subsingleton ∧ S = real X ∧ SignedPoint o ω
  | d+1 => fun X S o ω =>
      Geometry normal (d+1) X S ∧ UniqueAt (Prescribed (IsCanonical normal d) o) ω

/-- Existence of an orientation and of its recursively prescribed form. -/
def PositiveGeometry (normal : Bool) (d : ℕ) (X : Set (CLine ι)) (S : Set (RLine ι)) : Prop :=
  ∃ (o : Oriented d (inside X S)) (ω : RationalForm d X), IsCanonical normal d X S o ω

theorem canonical_zero {o : Oriented 0 (inside X S)} {ω : RationalForm 0 X} :
    IsCanonical normal 0 X S o ω ↔
      Geometry normal 0 X S ∧ X.Subsingleton ∧ S = real X ∧ SignedPoint o ω := Iff.rfl

theorem canonical_succ {o : Oriented (d+1) (inside X S)} {ω : RationalForm (d+1) X} :
    IsCanonical normal (d+1) X S o ω ↔ Geometry normal (d+1) X S ∧
      Prescribed (IsCanonical normal d) o ω ∧
      ∀ η, Prescribed (IsCanonical normal d) o η → η = ω := Iff.rfl

theorem IsCanonical.geometry {o : Oriented d (inside X S)} {ω : RationalForm d X}
    (h : IsCanonical normal d X S o ω) : Geometry normal d X S := by
  cases d <;> exact h.1

theorem IsCanonical.nonzero {o : Oriented d (inside X S)} {ω : RationalForm d X}
    (h : IsCanonical normal d X S o ω) : ∃ a : Expression d X, form a = ω ∧ a.val.NonzeroOn X := by
  cases d with
  | zero =>
    obtain ⟨_,a,he,hn,_⟩ := h.2.2.2
    exact ⟨a,he,hn⟩
  | succ =>
    obtain ⟨a,he,hn,_⟩ := h.2.1
    exact ⟨a,he,hn⟩

theorem IsCanonical.child {o : Oriented (d+1) (inside X S)} {ω : RationalForm (d+1) X}
    (h : IsCanonical normal (d+1) X S o ω) (hd : divisor X S Y d) :
    ∃ (b : Oriented d (inside Y (piece X S Y))) (e : Expression d Y),
      Induced o b ∧ IsCanonical normal d Y (piece X S Y) b (form e) ∧
      ∃ a : Expression (d+1) X, form a = ω ∧ NoOtherPoles a.val X S ∧ Residue a.val e.val X Y := by
  obtain ⟨a,he,_,hn,hc⟩ := h.2.1
  obtain ⟨b,e,hb,hf,hr⟩ := hc Y hd
  exact ⟨b,e,hb,hf,a,he,hn,hr⟩

theorem PositiveGeometry.recursive (h : PositiveGeometry normal d X S) :
    Recursive d X S := by
  induction d generalizing X S with
  | zero =>
    obtain ⟨o,ω,h₀⟩ := h
    exact ⟨h₀.geometry.region o,h₀.2.1,h₀.2.2.1⟩
  | succ d ih =>
    obtain ⟨o,ω,hp⟩ := h
    refine ⟨hp.geometry.region o,?_⟩
    intro Y hd
    obtain ⟨b,e,_,hf,_⟩ := hp.child hd
    exact ih ⟨b,form e,hf⟩

end Boundary.Canonical
