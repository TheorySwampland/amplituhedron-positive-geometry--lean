import Projection.Residue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Every valid rational formula is analytic on its smooth domain

A chart of the variety can use a different pivot from the expression.
Derive the coordinate transition and the analyticity of the Jacobian.
The pullback formula then holds for any differentiable reparametrization
into the chart at a point of the formula's domain.
-/

noncomputable section

namespace Boundary.Canonical

open Set Topology Filter Projective Projectivization MvPolynomial

variable {ι : Type} [Fintype ι] {d : ℕ} {X : Set (CLine ι)}
  {u : Parameter ℂ d}

theorem HolChart.analytic_coordinate (c : HolChart d X) (hu : u ∈ c.chart.target)
    {i : ι} (hi : c.point u ∈ affineOpen i) (j : ι) :
    AnalyticAt ℂ (fun v => affine i (c.point v) j) u := by
  have ha (k : ι) : AnalyticAt ℂ (fun v => affine c.pivot (c.point v) k) u :=
    ((ContinuousLinearMap.proj k : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp (c.analytic u hu)
  have hn : affine c.pivot (c.point u) i ≠ 0 :=
    div_ne_zero hi (c.in_chart u hu)
  apply ((ha j).div (ha i) hn).congr
  filter_upwards [c.chart.open_target.mem_nhds hu] with v hv
  exact div_div_div_cancel_right₀ (show (c.point v).rep c.pivot ≠ 0 from c.in_chart v hv) _ _

theorem HolChart.analytic_affine (c : HolChart d X) (hu : u ∈ c.chart.target)
    {i : ι} (hi : c.point u ∈ affineOpen i) :
    AnalyticAt ℂ (affine i ∘ c.point) u := by
  exact analyticAt_pi_iff.mpr (c.analytic_coordinate hu hi)

theorem TopForm.analytic_selected (a : TopForm ι d) (c : HolChart d X)
    (hu : u ∈ c.chart.target) (ha : c.point u ∈ a.domain) (I : Fin d → ι) :
    AnalyticAt ℂ (a.selected c.point I) u := by
  exact analyticAt_pi_iff.mpr fun j => c.analytic_coordinate hu ha.1 (I j)

theorem TopForm.analytic_coefficient (a : TopForm ι d) (c : HolChart d X)
    (hu : u ∈ c.chart.target) (ha : c.point u ∈ a.domain) (I : Fin d → ι) :
    AnalyticAt ℂ (fun v => a.coefficient (c.point v) I) u := by
  have h := c.analytic_affine hu ha.1
  have hpoly (p : MvPolynomial ι ℂ) :
      AnalyticAt ℂ (fun v => eval (affine a.pivot (c.point v)) p) u :=
    (AnalyticOnNhd.eval_mvPolynomial p _ (mem_univ _)).comp h
  exact (hpoly _).div (hpoly _) ha.2

theorem analytic_jacobian {f : Parameter ℂ d → Parameter ℂ d}
    (hf : AnalyticAt ℂ f u) : AnalyticAt ℂ (fun v => (fderiv ℂ f v).det) u := by
  have he (i j : Fin d) :
      AnalyticAt ℂ (fun v => LinearMap.toMatrix' (fderiv ℂ f v).toLinearMap i j) u := by
    let L := ContinuousLinearMap.apply ℂ (Parameter ℂ d) ((Pi.single j 1 : Parameter ℂ d))
    have h := (L.analyticAt _).comp hf.fderiv
    exact ((ContinuousLinearMap.proj i : Parameter ℂ d →L[ℂ] ℂ).analyticAt _).comp h
  simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => AnalyticAt.mul analyticAt_const ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => he (σ i) i

theorem TopForm.analytic_pull (a : TopForm ι d) (c : HolChart d X)
    (hu : u ∈ c.chart.target) (ha : c.point u ∈ a.domain) :
    AnalyticAt ℂ (a.pull c.point) u := by
  unfold pull
  exact Finset.analyticAt_fun_sum _ fun I _ =>
    (a.analytic_coefficient c hu ha I).mul (analytic_jacobian (a.analytic_selected c hu ha I))

theorem TopForm.regular {a : TopForm ι d} {p : CLine ι} (ha : p ∈ a.domain) :
    RegularAt a X p := by
  intro c u hu hp
  exact ⟨a.pull c.point,a.analytic_pull c hu (hp.symm ▸ ha),Eventually.of_forall fun _ _ => rfl⟩

theorem TopForm.pull_change (a : TopForm ι d) (c : HolChart d X)
    {f : Parameter ℂ d → Parameter ℂ d} (hf : DifferentiableAt ℂ f u)
    (hu : f u ∈ c.chart.target) (ha : c.point (f u) ∈ a.domain) :
    a.pull (c.point ∘ f) u = a.pull c.point (f u) * (fderiv ℂ f u).det :=
  a.pull_comp hf (fun i => (a.analytic_selected c hu ha i).differentiableAt)

theorem SimpleAt.outside_domain {Y : Set (CLine ι)} {p : CLine ι}
    {a : TopForm ι (d+1)} {b : TopForm ι d} {c : Adapted d X Y p}
    (hs : SimpleAt a b c) (ha : a.RationalOn X) : p ∉ a.domain :=
  fun hm => hs.nonremovable ha (TopForm.regular hm)

end Boundary.Canonical
