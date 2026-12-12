import Boundary.ProjectiveTree
import TauCeti.Topology.Algebra.Projectivization
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Affine coordinates and smooth points of projective varieties

In this file ordinary complex topology is used for holomorphic charts.
Zariski topology is supplied explicitly for a dense open and the test for
normality uses the coordinate rings of the nonempty standard affine charts.
-/

noncomputable section

namespace Boundary.Canonical

open Set Topology Projective Projectivization MvPolynomial

abbrev Parameter (K : Type) (d : ℕ) := Fin d → K

variable {ι K : Type} [Field K]

/-- Use the coordinate section xᵢ = 1, retaining the constant i-th
coordinate. Only applied to points in the corresponding affine open. -/
def affine (i : ι) (p : Projectivization K (ι → K)) : ι → K :=
  fun j => p.rep j / p.rep i

theorem affine_mk (i : ι) (x : ι → K) (hx : x ≠ 0) :
    affine i (mk K x hx) = fun j => x j / x i := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K x hx
  funext j
  simp only [affine,← ha,Units.smul_def,Pi.smul_apply,smul_eq_mul]
  exact mul_div_mul_left _ _ a.ne_zero

theorem affine_self {p : Projectivization K (ι → K)} {i : ι} (h : p ∈ affineOpen i) :
    affine i p i = 1 := div_self h

/-- Standard chart with the constant coordinate included. -/
def affinePart (X : Set (CLine ι)) (i : ι) := affine i '' (X ∩ affineOpen i)

abbrev ChartRing (X : Set (CLine ι)) (i : ι) :=
  MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ (affinePart X i)

/-- Appendix A.2, used separately from the version without normality. -/
def Normal (X : Set (CLine ι)) : Prop :=
  ∀ i, (X ∩ affineOpen i).Nonempty → IsDomain (ChartRing X i) ∧ IsIntegrallyClosed (ChartRing X i)

/-- Relative Zariski open, dense in the given closed complex variety. -/
def DenseOpen (X D : Set (CLine ι)) : Prop :=
  (∃ U, @IsOpen _ (zariski ι) U ∧ D = X ∩ U) ∧ @closure _ (zariski ι) D = X

theorem DenseOpen.subset {X D : Set (CLine ι)} (h : DenseOpen X D) : D ⊆ X := by
  obtain ⟨⟨_,_,rfl⟩,_⟩ := h
  exact inter_subset_left

theorem DenseOpen.nonempty {X D : Set (CLine ι)} (h : DenseOpen X D) (hx : X.Nonempty) :
    D.Nonempty := by
  let _ : TopologicalSpace (CLine ι) := zariski ι
  exact closure_nonempty_iff.mp (h.2.symm ▸ hx)

variable [Fintype ι]

/-- An analytic local parametrization with open image in X and injective
ambient differential. The topology on X here is the ordinary one. -/
structure HolChart (d : ℕ) (X : Set (CLine ι)) where
  chart : OpenPartialHomeomorph X (Parameter ℂ d)
  pivot : ι
  in_chart : ∀ u ∈ chart.target, (chart.symm u).val ∈ affineOpen pivot
  analytic : ∀ u ∈ chart.target, AnalyticAt ℂ (fun v => affine pivot (chart.symm v).val) u
  immersion : ∀ u ∈ chart.target,
    Function.Injective (fderiv ℂ (fun v => affine pivot (chart.symm v).val) u)

variable {d : ℕ} {X : Set (CLine ι)}

def HolChart.point (c : HolChart d X) (u : Parameter ℂ d) := (c.chart.symm u).val

def Smooth (d : ℕ) (X : Set (CLine ι)) (x : CLine ι) : Prop :=
  ∃ (c : HolChart d X) (u : Parameter ℂ d), u ∈ c.chart.target ∧ c.point u = x

theorem Smooth.mem {x : CLine ι} (h : Smooth d X x) : x ∈ X := by
  obtain ⟨c,u,_,rfl⟩ := h
  exact (c.chart.symm u).property

end Boundary.Canonical
