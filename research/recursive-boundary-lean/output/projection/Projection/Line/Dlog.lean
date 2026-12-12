import Projection.Line.Derivative

/-!
# The rational expression dt/t on the projective line

Compute the coefficient for every analytic chart on the usable domain.
In the second chart the parameter is reciprocal, giving the negative sign.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Filter Topology Projective Projectivization MvPolynomial

def dlog : TopForm (Fin 2) 1 where
  pivot := 0
  numerator I := if I = vec 1 then 1 else 0
  denominator := X 1

def sign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := rfl
@[simp] theorem sign_one : sign 1 = -1 := rfl
theorem sign_ne_zero (i : Fin 2) : sign i ≠ 0 := by fin_cases i <;> simp

theorem dlog_domain (x : P ℂ) :
    x ∈ dlog.domain ↔ x ∈ affineOpen 0 ∧ x ∈ affineOpen 1 := by
  change (x ∈ affineOpen 0 ∧ eval (affine 0 x) (X 1) ≠ 0) ↔ _
  rw [eval_X]
  exact and_congr_right fun h => coord_ne h

theorem dlog_domain_iff (i : Fin 2) (x : P ℂ) :
    x ∈ dlog.domain ↔ x ∈ affineOpen i ∧ coord i x ≠ 0 := by
  rw [dlog_domain]
  suffices x ∈ affineOpen 0 ∧ x ∈ affineOpen 1 ↔ x ∈ affineOpen i ∧ x ∈ affineOpen (other i) from
    this.trans (and_congr_right fun h => (coord_ne h).symm)
  fin_cases i
  · rfl
  · exact and_comm

theorem dlog_missing (x : P ℂ) :
    x ∈ dlog.domain ↔ x ≠ axis ℂ 0 ∧ x ≠ axis ℂ 1 := by
  rw [dlog_domain,← away,← away,other_zero,other_one,and_comm]

theorem param_domain (i : Fin 2) (u : V ℂ) :
    param i u ∈ dlog.domain ↔ u 0 ≠ 0 := by
  rw [dlog_domain_iff i,coord_param,and_iff_right (param_mem i u)]

variable {c : HolChart 1 (univ : Set (P ℂ))} {z : ℂ}

theorem dlog_pull (hc : vec z ∈ c.chart.target) (ha : c.point (vec z) ∈ dlog.domain) :
    dlog.pull c.point (vec z) = deriv (localParameter 0 c.point) z / localParameter 0 c.point z := by
  rw [TopForm.pull,Finset.sum_eq_single (vec 1)]
  · rw [det_deriv (dlog.analytic_selected c hc ha (vec 1)).differentiableAt]
    have he : (fun w => dlog.selected c.point (vec 1) (vec w) 0) = localParameter 0 c.point := rfl
    rw [he]
    have hb : dlog.coefficient (c.point (vec z)) (vec 1) = 1 / localParameter 0 c.point z := by
      simp only [TopForm.coefficient,dlog,ite_true,map_one,eval_X]
      rfl
    rw [hb,one_div,mul_comm,div_eq_mul_inv]
  · intro I _ hi
    simp [TopForm.coefficient,dlog,hi]
  · simp

theorem dlog_local (i : Fin 2) (hc : vec z ∈ c.chart.target)
    (ha : c.point (vec z) ∈ dlog.domain) :
    dlog.pull c.point (vec z) =
      sign i * (deriv (localParameter i c.point) z / localParameter i c.point z) := by
  rw [dlog_pull hc ha]
  fin_cases i
  · simp
  · have he : localParameter 1 c.point = fun t => (localParameter 0 c.point t)⁻¹ :=
      funext fun t => coord_other 0 _
    have hn : localParameter 0 c.point z ≠ 0 := ((dlog_domain_iff 0 _).mp ha).2
    have hd := analytic_local hc ((dlog_domain_iff 0 _).mp ha).1
    change _ = sign 1 * (deriv (localParameter 1 c.point) z / localParameter 1 c.point z)
    rw [he,deriv_fun_inv'' hd.differentiableAt hn,sign_one]
    field_simp

theorem dlog_param (i : Fin 2) {z : ℂ} (h : z ≠ 0) :
    dlog.pull (param i) (vec z) = sign i / z := by
  have hm := dlog_local (c := chart i) (z := z) i (chart_target i _) ((param_domain _ _).mpr h)
  have he : localParameter i (param (K := ℂ) i) = id := funext fun _ => coord_param i _
  rw [chart_point,he,deriv_id,id_eq,← mul_div_assoc,mul_one] at hm
  exact hm

theorem dlog_nonzero : dlog.NonzeroOn univ := by
  refine ⟨chart 0,vec 1,chart_target _ _,(param_domain _ _).mpr one_ne_zero,?_⟩
  rw [chart_point,dlog_param _ one_ne_zero,sign_zero,div_one]
  exact one_ne_zero

end Boundary.Canonical.Line
