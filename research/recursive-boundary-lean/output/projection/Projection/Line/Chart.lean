import Projection.Line.Coordinate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Analytic and smooth immersion charts of the projective line

Normalize one coordinate to one. The other coordinate is a local parameter.
Both real and complex charts use the same order of the two axes.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Filter Projective Projectivization

variable {K : Type} [NontriviallyNormedField K]

theorem analytic_vec (z : K) : AnalyticAt K vec z :=
  analyticAt_pi_iff.mpr fun _ => analyticAt_id

theorem deriv_vec (z : K) : HasDerivAt vec (vec 1) z :=
  hasDerivAt_pi.mpr fun _ => hasDerivAt_id' _

theorem analytic_param (i : Fin 2) (u : V K) :
    AnalyticAt K (fun v => affine i (param i v)) u := by
  apply analyticAt_pi_iff.mpr
  intro j
  rcases either i j with h|h <;> subst j
  · have he : (fun v : V K => affine i (param i v) i) = fun _ => 1 :=
      funext fun v => affine_self (param_mem i v)
    rw [he]
    exact analyticAt_const
  · have he : (fun v : V K => affine i (param i v) (other i)) = fun u => u 0 :=
      funext fun v => coord_param i v
    rw [he]
    exact (ContinuousLinearMap.proj 0 : V K →L[K] K).analyticAt _

theorem immersion_param (i : Fin 2) (u : V K) :
    Function.Injective (fderiv K (fun v => affine i (param i v)) u) := by
  let g : V K → Fin 2 → K := fun v => affine i (param i v)
  have he : (fun v => g v (other i)) = fun v => v 0 := funext fun v => coord_param i v
  have hc := fderiv_apply (show DifferentiableAt K g u from (analytic_param i u).differentiableAt)
    (other i)
  rw [he] at hc
  change fderiv K (ContinuousLinearMap.proj 0 : V K →L[K] K) u = _ at hc
  rw [ContinuousLinearMap.fderiv] at hc
  have h (v : V K) : v 0 = fderiv K g u v (other i) := DFunLike.congr_fun hc v
  intro v w hv
  exact (vec_zero_apply v).symm.trans
    ((congrArg vec ((h v).trans ((congrFun hv (other i)).trans (h w).symm))).trans (vec_zero_apply w))

theorem real_param (i : Fin 2) (u : V ℝ) : ImmersionAt (param i) u :=
  ⟨i,param_mem i u,(analytic_param i u).contDiffAt,immersion_param i u⟩

def chart (i : Fin 2) : HolChart 1 (univ : Set (P ℂ)) where
  chart := (Homeomorph.Set.univ _).toOpenPartialHomeomorph.trans (affineOpenPartialHomeomorph i)
  pivot := i
  in_chart u _ := param_mem i u
  analytic u _ := analytic_param i u
  immersion u _ := immersion_param i u

@[simp] theorem chart_point (i : Fin 2) : (chart i).point = param i := rfl

theorem chart_target (i : Fin 2) (u : V ℂ) : u ∈ (chart i).chart.target :=
  ⟨mem_univ _,mem_univ _⟩

theorem smooth (p : P ℂ) : Smooth 1 univ p := by
  obtain ⟨i,hi⟩ := exists_mem_affineOpen p
  exact ⟨chart i,_,chart_target _ _,param_coord hi⟩

theorem axis_param_iff (i : Fin 2) (u : V K) : param i u = axis K i ↔ u 0 = 0 := by
  rw [axis,(param_open i).injective.eq_iff,vec_eq_zero]

def atAxis (i : Fin 2) : Adapted 0 univ {axis ℂ i} (axis ℂ i) where
  parent := chart i
  child := pointChart (axis ℂ i)
  parent_open := chart_target _ _
  child_open := mem_univ _
  above := rfl
  below := ((pointChart (axis ℂ i)).chart.symm 0).property
  equation := Eventually.of_forall fun u => axis_param_iff i u
  restrict := Eventually.of_forall fun u => by
    rw [Subsingleton.elim u 0,face_zero]
    exact (show (pointChart (axis ℂ i)).point 0 = axis ℂ i from
      ((pointChart (axis ℂ i)).chart.symm 0).property).symm

end Boundary.Canonical.Line
