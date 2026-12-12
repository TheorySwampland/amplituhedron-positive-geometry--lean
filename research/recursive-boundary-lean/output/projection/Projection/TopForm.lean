import Projection.Coordinate
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Rational top forms in affine coordinates on a projective variety

Use a common denominator and a finite sum of exterior products of
coordinate differentials. The coefficient on a local parametrization
is the sum of the corresponding Jacobian determinants. Two expressions
denote the same rational form when they agree on a common dense open.
-/

noncomputable section

namespace Boundary.Canonical

open Set Topology Filter Projective Projectivization MvPolynomial

variable {ι : Type} {d : ℕ} {X D U : Set (CLine ι)}

theorem DenseOpen.inter (h : DenseOpen X D) (k : DenseOpen X U) : DenseOpen X (D ∩ U) := by
  let _ : TopologicalSpace (CLine ι) := zariski ι
  obtain ⟨⟨A,ha,rfl⟩,he⟩ := h
  obtain ⟨⟨B,hb,rfl⟩,hf⟩ := k
  refine ⟨⟨A ∩ B,ha.inter hb,by grind⟩,?_⟩
  refine Set.Subset.antisymm ((closure_mono inter_subset_left).trans he.le) ?_
  refine he.ge.trans (closure_minimal ?_ isClosed_closure)
  rintro x ⟨hx,hxa⟩
  apply mem_closure_iff.mpr
  intro V hv hxv
  obtain ⟨y,⟨hy,hya⟩,hys⟩ :=
    mem_closure_iff.mp (hf.ge hx) (V ∩ A) (hv.inter ha) ⟨hxv,hxa⟩
  exact ⟨y,hy,⟨hys.1,hya⟩,hys⟩

/-- A finite sum Σ (p_I / q) dx_{I₁} ∧ ... ∧ dx_{I_d}, in the section
where the pivot coordinate is one. Repetitions in I contribute zero. -/
structure TopForm (ι : Type) (d : ℕ) where
  pivot : ι
  numerator : (Fin d → ι) → MvPolynomial ι ℂ
  denominator : MvPolynomial ι ℂ

namespace TopForm

variable (ω : TopForm ι d)

def domain : Set (CLine ι) :=
  {x | x ∈ affineOpen ω.pivot ∧ eval (affine ω.pivot x) ω.denominator ≠ 0}

def coefficient (x : CLine ι) (I : Fin d → ι) :=
  eval (affine ω.pivot x) (ω.numerator I) / eval (affine ω.pivot x) ω.denominator

def selected (g : Parameter ℂ d → CLine ι) (I : Fin d → ι) (u : Parameter ℂ d) : Parameter ℂ d :=
  affine ω.pivot (g u) ∘ I

variable [Fintype ι]

def pull (g : Parameter ℂ d → CLine ι) (u : Parameter ℂ d) : ℂ :=
  ∑ I : Fin d → ι, ω.coefficient (g u) I * (fderiv ℂ (ω.selected g I) u).det

/-- The usual top-form Jacobian factor under reparametrization. -/
theorem pull_comp {f : Parameter ℂ d → Parameter ℂ d} {g : Parameter ℂ d → CLine ι}
    {u : Parameter ℂ d} (hf : DifferentiableAt ℂ f u)
    (hg : ∀ I, DifferentiableAt ℂ (ω.selected g I) (f u)) :
    ω.pull (g ∘ f) u = ω.pull g (f u) * (fderiv ℂ f u).det := by
  rw [pull,pull,Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [show ω.selected (g ∘ f) I = ω.selected g I ∘ f from rfl,
    fderiv_comp u (hg I) hf,Function.comp_apply,mul_assoc]
  exact congrArg _ (LinearMap.det_comp _ _)

/-- The expression is usable on a dense Zariski open. Its domain is
locally dense on every analytic chart, including near a candidate pole. -/
def RationalOn (X : Set (CLine ι)) : Prop :=
  DenseOpen X (X ∩ ω.domain) ∧
  ∀ c : HolChart d X, ∀ u ∈ c.chart.target, ∃ᶠ v in 𝓝 u, c.point v ∈ ω.domain

/-- Nonzero as a rational differential on the variety. -/
def NonzeroOn (X : Set (CLine ι)) : Prop :=
  ∃ (c : HolChart d X) (u : Parameter ℂ d), u ∈ c.chart.target ∧
    c.point u ∈ ω.domain ∧ ω.pull c.point u ≠ 0

/-- The common open is measured in X, not in the surrounding space. -/
def Same (η : TopForm ι d) (X : Set (CLine ι)) : Prop :=
  ∃ D, DenseOpen X D ∧ D ⊆ ω.domain ∩ η.domain ∧
    ∀ (c : HolChart d X) (u : Parameter ℂ d), u ∈ c.chart.target → c.point u ∈ D →
      ω.pull c.point u = η.pull c.point u

variable {ω} {η θ : TopForm ι d}

theorem RationalOn.same (h : ω.RationalOn X) : ω.Same ω X :=
  ⟨_,h.1,fun _ hx => ⟨hx.2,hx.2⟩,fun _ _ _ _ => rfl⟩

theorem Same.symm (h : ω.Same η X) : η.Same ω X := by
  obtain ⟨D,hd,hs,he⟩ := h
  exact ⟨D,hd,fun _ hx => ⟨(hs hx).2,(hs hx).1⟩,fun c u hu hx => (he c u hu hx).symm⟩

theorem Same.trans (h : ω.Same η X) (k : η.Same θ X) : ω.Same θ X := by
  obtain ⟨D,hd,hs,he⟩ := h
  obtain ⟨U,hu,hv,hf⟩ := k
  exact ⟨_,hd.inter hu,fun _ hx => ⟨(hs hx.1).1,(hv hx.2).2⟩,
    fun c u ht hx => (he c u ht hx.1).trans (hf c u ht hx.2)⟩

/-- Rational forms are expressions modulo equality on a dense open. -/
def equivalence (X : Set (CLine ι)) (d : ℕ) : Setoid {ω : TopForm ι d // ω.RationalOn X} where
  r a b := a.val.Same b.val X
  iseqv := ⟨fun a => a.property.same,fun {_ _} h => h.symm,fun {_ _ _} h k => h.trans k⟩

end TopForm

abbrev RationalForm [Fintype ι] (d : ℕ) (X : Set (CLine ι)) :=
  Quotient (TopForm.equivalence X d)

end Boundary.Canonical
