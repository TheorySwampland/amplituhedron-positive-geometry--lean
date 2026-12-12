import Projection.Line.Prescription

/-!
# Change of coefficient of an arbitrary rational one-form on the line

On overlapping charts the normalized coefficients t f(t) and s g(s)
are negatives of each other. Agreement on the first affine coordinate
suffices for equality of rational forms.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Filter Topology Projective Projectivization

def value (a : Differential) (i : Fin 2) (z : ℂ) := a.pull (param i) (vec z)

theorem pull_congr (a : Differential) {f g : V ℂ → P ℂ} {u : V ℂ} (he : f =ᶠ[𝓝 u] g) :
    a.pull f u = a.pull g u := by
  unfold TopForm.pull
  refine Finset.sum_congr rfl fun I _ => ?_
  have hh : a.selected f I =ᶠ[𝓝 u] a.selected g I :=
    he.mono fun v hv => by rw [TopForm.selected,TopForm.selected,hv]
  rw [he.self_of_nhds,hh.fderiv_eq]

theorem in_coordinate (a : Differential) {i : Fin 2}
    {c : HolChart 1 (univ : Set (P ℂ))} {z : ℂ}
    (hu : vec z ∈ c.chart.target) (hm : c.point (vec z) ∈ a.domain)
    (hi : c.point (vec z) ∈ affineOpen i) :
    a.pull c.point (vec z) =
      value a i (coord i (c.point (vec z))) * deriv (localParameter i c.point) z := by
  let f : V ℂ → V ℂ := fun u => vec (coord i (c.point u))
  have hf : DifferentiableAt ℂ f (vec z) :=
    ((analytic_vec _).comp (c.analytic_coordinate hu hi (other i))).differentiableAt
  have hc : ContinuousAt c.point (vec z) :=
    continuous_subtypeVal.continuousAt.comp (c.chart.continuousAt_symm hu)
  have he : c.point =ᶠ[𝓝 (vec z)] (chart i).point ∘ f :=
    (hc.eventually ((isOpen_affineOpen i).eventually_mem hi)).mono fun _ hx => (param_coord hx).symm
  have hd : (chart i).point (f (vec z)) ∈ a.domain := by
    exact (show c.point (vec z) = (chart i).point (f (vec z)) from he.self_of_nhds) ▸ hm
  rw [pull_congr a he,a.pull_change (chart i) hf (chart_target _ _) hd,det_deriv hf]
  rfl

theorem scalar_swap {z : ℂ} (hz : z ≠ 0) : scalar 1 z⁻¹ = scalar 0 z := by
  have h := (dlog_domain _).mp ((param_domain 0 (vec z)).mpr hz)
  have he : coord 1 (scalar 0 z) = z⁻¹ := by
    change coord (other 0) (param 0 (vec z)) = _
    rw [coord_other,coord_param,vec_apply]
  rw [scalar,← he]
  exact param_coord h.2

theorem log_swap (a : Differential) {z : ℂ} (hz : z ≠ 0) (ha : scalar 0 z ∈ a.domain) :
    z * value a 0 z = -(z⁻¹ * value a 1 z⁻¹) := by
  have h := (dlog_domain _).mp ((param_domain 0 (vec z)).mpr hz)
  have he := in_coordinate a (c := chart 0) (z := z) (chart_target 0 _) ha h.2
  have hs : localParameter 1 (param (K := ℂ) 0) = fun t => t⁻¹ := by
    funext t
    change coord (other 0) (param 0 (vec t)) = _
    rw [coord_other,coord_param,vec_apply]
  rw [chart_point,hs,deriv_inv] at he
  change value a 0 z = value a 1 (localParameter 1 (param 0) z) * _ at he
  rw [hs] at he
  rw [he]
  field_simp

theorem eq_of_value {a : Formula}
    (he : ∀ z : ℂ, z ≠ 0 → scalar 0 z ∈ a.val.domain → z * value a.val 0 z = 1) :
    form a = form dlogExpression := by
  apply (form_eq_iff _ _).mpr
  refine ⟨_,a.property.1.inter dlog_dense,fun _ hx => ⟨hx.1.2,hx.2⟩,?_⟩
  intro c u hu hm
  obtain ⟨z,rfl⟩ : ∃ z, vec z = u := ⟨u 0,vec_zero_apply u⟩
  obtain ⟨hi,hn⟩ := (dlog_domain_iff 0 _).mp hm.2
  let t := coord 0 (c.point (vec z))
  have ht : scalar 0 t = c.point (vec z) := param_coord hi
  have hp := he t hn (ht.symm ▸ hm.1.2)
  have hv : value a.val 0 t = value dlog 0 t := by
    rw [show value dlog 0 t = sign 0 / t from dlog_param _ hn,sign_zero,eq_div_iff hn,mul_comm]
    exact hp
  exact (in_coordinate _ hu hm.1.2 hi).trans
    ((congrArg (· * deriv (localParameter 0 c.point) z) hv).trans
      (in_coordinate dlog hu hm.2 hi).symm)

end Boundary.Canonical.Line
