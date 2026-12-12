import Projection.Collar
import Projection.TopForm

/-!
# Simple poles with the differential dz/z on the right

A holomorphic parameter in the last slot cuts out the divisor. On a
Zariski-dense open of the divisor the coefficient of a top form, multiplied
by that parameter, extends analytically. Restriction at zero gives the
coefficient of the child form in the first coordinates. The condition is
tested in every adapted chart there, with existence of such charts required.
-/

noncomputable section

namespace Boundary.Canonical

open Set Filter Topology Projective

variable {ι : Type} [Fintype ι] {d : ℕ}
  {X Y : Set (CLine ι)} {p : CLine ι}

/-- Both manifolds are charted at p. The same first d coordinates are
used on Y and on the hyperplane z = 0 inside the parent. -/
structure Adapted (d : ℕ) (X Y : Set (CLine ι)) (p : CLine ι) where
  parent : HolChart (d+1) X
  child : HolChart d Y
  parent_open : 0 ∈ parent.chart.target
  child_open : 0 ∈ child.chart.target
  above : parent.point 0 = p
  below : child.point 0 = p
  equation : ∀ᶠ u in 𝓝 0, parent.point u ∈ Y ↔ u (Fin.last d) = 0
  restrict : ∀ᶠ v in 𝓝 0, parent.point (face v) = child.point v

def RegularAt (ω : TopForm ι d) (X : Set (CLine ι)) (p : CLine ι) : Prop :=
  ∀ (c : HolChart d X) (a : Parameter ℂ d), a ∈ c.chart.target → c.point a = p →
    ∃ f : Parameter ℂ d → ℂ, AnalyticAt ℂ f a ∧
      ∀ᶠ u in 𝓝 a, c.point u ∈ ω.domain → f u = ω.pull c.point u

/-- A.2 defines rational forms on the smooth part of X. At every point
there outside the specified divisors we require holomorphic extension. -/
def NoOtherPoles (ω : TopForm ι (d+1)) (X : Set (CLine ι)) (S : Set (RLine ι)) : Prop :=
  ∀ p, Smooth (d+1) X p → (∀ Y, divisor X S Y d → p ∉ Y) → RegularAt ω X p

def LogCoefficient (ω : TopForm ι (d+1)) (c : Adapted d X Y p)
    (f : Parameter ℂ (d+1) → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧
  ∀ᶠ u in 𝓝 0, c.parent.point u ∈ ω.domain →
    f u = u (Fin.last d) * ω.pull c.parent.point u

def SimpleAt (ω : TopForm ι (d+1)) (η : TopForm ι d) (c : Adapted d X Y p) : Prop :=
  ∃ f, LogCoefficient ω c f ∧ f 0 ≠ 0 ∧
    ∀ᶠ v in 𝓝 0, c.child.point v ∈ η.domain ∧ f (face v) = η.pull c.child.point v

def Residue (ω : TopForm ι (d+1)) (η : TopForm ι d) (X Y : Set (CLine ι)) : Prop :=
  ∃ D, DenseOpen Y D ∧ D.Nonempty ∧
    ∀ p ∈ D, Nonempty (Adapted d X Y p) ∧ ∀ c : Adapted d X Y p, SimpleAt ω η c

variable {ω : TopForm ι (d+1)} {η : TopForm ι d} {c : Adapted d X Y p}
  {f : Parameter ℂ (d+1) → ℂ}

theorem LogCoefficient.unique_value (hω : ω.RationalOn X) (hf : LogCoefficient ω c f)
    {g : Parameter ℂ (d+1) → ℂ} (hg : ContinuousAt g 0)
    (he : ∀ᶠ u in 𝓝 0, c.parent.point u ∈ ω.domain →
      g u = u (Fin.last d) * ω.pull c.parent.point u) : f 0 = g 0 := by
  by_contra hn
  have hn' := (hf.1.continuousAt.ne_iff_eventually_ne hg).mp hn
  obtain ⟨u,hu,hv,hw,hne⟩ := ((hω.2 c.parent 0 c.parent_open).and_eventually
    (hf.2.and (he.and hn'))).exists
  exact hne ((hv hu).trans (hw hu).symm)

theorem SimpleAt.nonremovable (hs : SimpleAt ω η c) (hω : ω.RationalOn X) :
    ¬ RegularAt ω X p := by
  rintro hr
  obtain ⟨f,hf,hn,_⟩ := hs
  obtain ⟨g,hg,he⟩ := hr c.parent 0 c.parent_open c.above
  have hc : ContinuousAt (fun u : Parameter ℂ (d+1) => u (Fin.last d) * g u) 0 :=
    (continuous_apply _).continuousAt.mul hg.continuousAt
  have hz := LogCoefficient.unique_value hω hf hc
    (he.mono fun u hu hx => congrArg (u (Fin.last d) * ·) (hu hx))
  exact hn (hz.trans (zero_mul _))

theorem SimpleAt.value (hs : SimpleAt ω η c) : p ∈ η.domain ∧ η.pull c.child.point 0 ≠ 0 := by
  obtain ⟨f,hf,hn,he⟩ := hs
  obtain ⟨hm,hv⟩ := he.self_of_nhds
  rw [face_zero] at hv
  rw [c.below] at hm
  exact ⟨hm,hv ▸ hn⟩

theorem Residue.genuine (h : Residue ω η X Y) (hω : ω.RationalOn X) :
    ∃ D, DenseOpen Y D ∧ D.Nonempty ∧ ∀ p ∈ D,
      Smooth (d+1) X p ∧ Smooth d Y p ∧ ¬ RegularAt ω X p ∧ p ∈ η.domain := by
  obtain ⟨D,hd,hn,hs⟩ := h
  refine ⟨D,hd,hn,fun p hp => ?_⟩
  obtain ⟨⟨c⟩,hc⟩ := hs p hp
  exact ⟨⟨c.parent,0,c.parent_open,c.above⟩,⟨c.child,0,c.child_open,c.below⟩,
    (hc c).nonremovable hω,(hc c).value.1⟩

theorem Residue.nonzero (h : Residue ω η X Y) : η.NonzeroOn Y := by
  obtain ⟨D,_,⟨p,hp⟩,hs⟩ := h
  obtain ⟨⟨c⟩,hc⟩ := hs p hp
  exact ⟨c.child,0,c.child_open,c.below.symm ▸ (hc c).value.1,(hc c).value.2⟩

end Boundary.Canonical
