import Projection.Form.Density

/-!
# The Kähler differential represented by a Plücker expression

Substitute the ratios of minors in the fraction field, then take actual
exterior products of universal differentials. The volume coefficient
evaluates to the analytic pullback on the full domain in every graph.
-/

noncomputable section

namespace Boundary.Canonical.FieldForm

open Projective Projectivization MvPolynomial Set Topology Filter KaehlerDifferential

attribute [local irreducible] Matrix.det Matrix.inv

abbrev Expression (k : ℕ) := TopForm (Labels k) (4*k)

variable {k : ℕ} (e : Positions k) (a : Expression k)

def ratio (j : Labels k) : K (4*k) :=
  embed _ (minor e j) / embed _ (minor e a.pivot)

def scalar (I : Fin (4*k) → Labels k) : K (4*k) :=
  substitute (ratio e a) (a.numerator I) / substitute (ratio e a) a.denominator

def symbol : Top (4*k) :=
  ∑ I : Fin (4*k) → Labels k, scalar e a I •
    exteriorPower.ιMulti (K (4*k)) (4*k) (fun j => D ℂ (K (4*k)) (ratio e a (I j)))

theorem pivot_rep (j : Labels k) :
    Rep (graph e ⁻¹' a.domain) (fun u => affine (Chart.pivot e) (graph e u) j)
      (embed _ (minor e j)) :=
  (Rep.poly _).congr fun u _ => eval_minor e u j

theorem ratio_rep (j : Labels k) :
    Rep (graph e ⁻¹' a.domain) (fun u => affine a.pivot (graph e u) j)
      (ratio e a j) := by
  have hn (u) (hu : u ∈ graph e ⁻¹' a.domain) :
      affine (Chart.pivot e) (graph e u) a.pivot ≠ 0 :=
    div_ne_zero hu.1 (Chart.param_mem _ _)
  apply ((pivot_rep e a j).div (pivot_rep e a a.pivot) hn).congr
  intro u _
  exact div_div_div_cancel_right₀ (show (graph e u).rep (Chart.pivot e) ≠ 0 from
    Chart.param_mem _ _) _ _

theorem scalar_rep (I : Fin (4*k) → Labels k) :
    Rep (graph e ⁻¹' a.domain) (fun u => a.coefficient (graph e u) I) (scalar e a I) := by
  have hp := Rep.polynomial (g := affine a.pivot ∘ graph e) (ratio_rep e a)
  exact (hp _).div (hp _) (fun _ hx => hx.2)

theorem pull_rep :
    Rep (graph e ⁻¹' a.domain) (a.pull (graph e)) (coefficient _ (symbol e a)) := by
  have ho := (zariski_analytic (domain_open a)).preimage (graph_continuous e)
  simp only [symbol,map_sum,map_smul,smul_eq_mul]
  refine Rep.sum _ fun I _ => (scalar_rep e a I).mul ?_
  rw [coefficient_derivatives (fun j => ratio e a (I j))]
  exact Rep.jacobian (g := a.selected (graph e) I) (fun i => ratio_rep e a (I i)) ho

theorem pivot_ne (ha : a.RationalOn (grass k)) : embed _ (minor e a.pivot) ≠ 0 := by
  obtain ⟨u,hu⟩ := graph_nonempty e ha.1
  exact (pivot_rep e a a.pivot).nonzero hu.2 (div_ne_zero hu.2.1 (Chart.param_mem _ _))

theorem denominator_ne (ha : a.RationalOn (grass k)) :
    substitute (ratio e a) a.denominator ≠ 0 := by
  obtain ⟨u,hu⟩ := graph_nonempty e ha.1
  exact (Rep.polynomial (g := affine a.pivot ∘ graph e) (ratio_rep e a) _).nonzero hu.2 hu.2.2


variable {a} {b : Expression k}

/-- Changing the parametrization away from a neighborhood cannot
affect the coefficient at the center. -/
theorem pull_congr {ι : Type} [Fintype ι] {d : ℕ} (a : TopForm ι d)
    {f g : Space d → CLine ι} {u : Space d} (he : f =ᶠ[𝓝 u] g) :
    a.pull f u = a.pull g u := by
  unfold TopForm.pull
  refine Finset.sum_congr rfl fun I _ => ?_
  have hh : a.selected f I =ᶠ[𝓝 u] a.selected g I :=
    he.mono fun v hv => by rw [TopForm.selected,TopForm.selected,hv]
  rw [he.self_of_nhds,hh.fderiv_eq]

def back (x : CLine (Labels k)) := affine (Chart.pivot e) x ∘ ordered e

theorem graph_back {x : CLine (Labels k)} (hx : x ∈ grass k)
    (hi : x ∈ affineOpen (Chart.pivot e)) : graph e (back e x) = x := by
  obtain ⟨u,rfl⟩ : x ∈ Set.range (graph e) := by rw [graph_range]; exact ⟨hx,hi⟩
  exact congrArg _ (read_graph e u)

theorem change (a : Expression k) (c : HolChart (4*k) (grass k))
    {u : Space (4*k)} (hu : u ∈ c.chart.target) (ha : c.point u ∈ a.domain)
    (hi : c.point u ∈ affineOpen (Chart.pivot e)) :
    a.pull c.point u = a.pull (graph e) (back e (c.point u)) *
      (fderiv ℂ (back e ∘ c.point) u).det := by
  have hf : DifferentiableAt ℂ (back e ∘ c.point) u :=
    (analyticAt_pi_iff.mpr fun j => c.analytic_coordinate hu hi (ordered e j)).differentiableAt
  have hc : ContinuousAt c.point u :=
    continuous_subtypeVal.continuousAt.comp (c.chart.continuousAt_symm hu)
  have he : c.point =ᶠ[𝓝 u] (graphChart e).point ∘ (back e ∘ c.point) :=
    (hc.eventually ((isOpen_affineOpen _).eventually_mem hi)).mono
      fun v hv => (graph_back e (c.chart.symm v).property hv).symm
  have hm : (graphChart e).point ((back e ∘ c.point) u) ∈ a.domain := by
    rw [graph_point,Function.comp_apply,graph_back e (x := c.point u) (c.chart.symm u).property hi]; exact ha
  rw [pull_congr a he,a.pull_change (graphChart e) hf (mem_univ _) hm]
  rfl

theorem symbol_eq (h : a.Same b (grass k)) : symbol e a = symbol e b := by
  obtain ⟨D,hd,hs,he⟩ := h
  apply coefficient_injective
  refine ((pull_rep e a).mono (S := graph e ⁻¹' a.domain) (T := graph e ⁻¹' D)
    (fun _ hu => (hs hu).1)).unique ((pull_rep e b).mono fun _ hu => (hs hu).2)
      (graph_open e hd) (graph_nonempty e hd) ?_
  exact fun _ hu => he (graphChart e) _ (mem_univ _) hu

theorem same_iff (hk : 1 ≤ k) (ha : a.RationalOn (grass k)) (hb : b.RationalOn (grass k)) :
    a.Same b (grass k) ↔ symbol e a = symbol e b := by
  refine ⟨symbol_eq e,fun h => ?_⟩
  refine ⟨_,(ha.1.inter hb.1).inter (pivot_dense hk e),
    fun _ hu => ⟨hu.1.1.2,hu.1.2.2⟩,?_⟩
  intro c u hu hh
  have hi := hh.2.2
  have hm : graph e (back e (c.point u)) = c.point u := graph_back e hh.2.1 hi
  rw [change e a c hu hh.1.1.2 hi,change e b c hu hh.1.2.2 hi]
  have hv := pull_rep e a
  rw [h] at hv
  exact congrArg (· * _) (hv.same_value (pull_rep e b)
    (by rw [mem_preimage,hm];exact hh.1.1.2) (by rw [mem_preimage,hm];exact hh.1.2.2))

theorem nonzero_iff (hk : 1 ≤ k) (ha : a.RationalOn (grass k)) :
    a.NonzeroOn (grass k) ↔ symbol e a ≠ 0 := by
  constructor
  · rintro ⟨c,u,hu,hm,hn⟩ he
    have he' := pull_rep e a
    rw [he,map_zero] at he'
    obtain ⟨v,⟨hv,hp⟩,ht,hne⟩ := ((frequent (ha.1.inter (pivot_dense hk e)) c hu).and_eventually
      ((c.chart.open_target.eventually_mem hu).and
      ((a.analytic_pull c hu hm).continuousAt.eventually_ne hn))).exists
    have h := he'.same_value (Rep.zero (S := univ)) (x := back e (c.point v))
      (by rw [mem_preimage,graph_back e hv.1 hp.2];exact hv.2) (mem_univ _)
    rw [change e a c ht hv.2 hp.2,h,zero_mul] at hne
    exact hne rfl
  · intro hn
    by_contra h
    apply hn
    apply coefficient_injective
    rw [map_zero]
    refine ((pull_rep e a).mono (T := graph e ⁻¹' (grass k ∩ a.domain)) fun _ hu => hu.2).unique
      Rep.zero (graph_open e ha.1) (graph_nonempty e ha.1) ?_
    intro u hu
    by_contra hh
    exact h ⟨graphChart e,u,mem_univ _,hu.2,hh⟩

end Boundary.Canonical.FieldForm
