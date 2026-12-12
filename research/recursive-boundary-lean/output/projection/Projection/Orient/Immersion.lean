import Projection.Orient.Open

/-!
# Full derivative rank in the original Plücker embedding

Normalize by any nonzero original minor. The inverse coordinates are
ratios of the transformed minors. Their derivative is a left inverse.
-/

noncomputable section

namespace Boundary.Projective.Orient

open Set Filter Topology Projectivization Canonical
open scoped ContDiff

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

theorem injective_derivative {K E F : Type} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]
    {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt K f x) (hg : DifferentiableAt K g (f x))
    (he : (g ∘ f) =ᶠ[𝓝 x] id) : Function.Injective (fderiv K f x) := by
  have hh := fderiv_comp x hg hf
  rw [he.fderiv_eq,fderiv_id] at hh
  have hl : Function.LeftInverse (fderiv K g (f x)) (fderiv K f x) :=
    fun v => DFunLike.congr_fun hh.symm v
  exact hl.injective

variable {k : ℕ} {B : Basis k} (hB : B.det ≠ 0) (e : Positions k)

abbrev Params (k : ℕ) := Parameter ℝ (4*k)

def evalVector (B : Basis k) (e : Positions k) (u : Params k) : Vec k :=
  toVector B e ((reorder k ℝ).symm u)

def parametrization (hB : B.det ≠ 0) (e : Positions k) (u : Params k) : RLine (Labels k) :=
  planeAt hB e ((reorder k ℝ).symm u)

def normalizedAt (hB : B.det ≠ 0) (e : Positions k) (i : Labels k) (u : Params k) : Vec k :=
  affine i (parametrization hB e u)

theorem normalized_eq (i : Labels k) (u : Params k) :
    normalizedAt hB e i u = (evalVector B e u i)⁻¹ • evalVector B e u := by
  rw [normalizedAt,parametrization,planeAt,affine_mk]
  funext j
  exact div_eq_inv_mul _ _

theorem analytic_vector (B : Basis k) (e : Positions k) (u : Params k) (i : Labels k) :
    AnalyticAt ℝ (fun x => evalVector B e x i) u := by
  obtain ⟨p,hp⟩ := toVector_poly B e i
  have he : (fun x => evalVector B e x i) =
      (fun x => MvPolynomial.eval ((reorder k ℝ).symm x) p) := funext fun x => hp _
  rw [he]
  exact AnalyticOnNhd.eval_continuousLinearMap (reorder k ℝ).symm.toContinuousLinearMap p _ (mem_univ _)

theorem analytic_normalized {u : Params k} {i : Labels k} (hi : evalVector B e u i ≠ 0) :
    AnalyticAt ℝ (normalizedAt hB e i) u := by
  apply analyticAt_pi_iff.mpr
  intro j
  have he : (fun x => normalizedAt hB e i x j) =
      (fun x => evalVector B e x j / evalVector B e x i) :=
    funext fun x => congrFun (affine_mk i _ (toVector_ne hB e ((reorder k ℝ).symm x))) j
  rw [he]
  exact (analytic_vector B e u j).div (analytic_vector B e u i) hi

theorem analytic_ratios {v : Vec k} (hn : act B v (Chart.pivot e) ≠ 0) :
    AnalyticAt ℝ (ratios B e) v := by
  have h (I : Labels k) : AnalyticAt ℝ (fun w => act B w I) v :=
    AnalyticOnNhd.eval_mvPolynomial (action B I) _ (mem_univ _)
  exact analyticAt_pi_iff.mpr fun _ => (h _).div (h _) hn

def readBack (B : Basis k) (e : Positions k) (v : Vec k) : Params k :=
  reorder k ℝ (ratios B e v)

theorem readBack_eq {u : Params k} {i : Labels k} (hi : evalVector B e u i ≠ 0) :
    readBack B e (normalizedAt hB e i u) = u := by
  rw [readBack,normalized_eq,ratios_smul _ _ (inv_ne_zero hi),evalVector,
    ratios_inverse hB,ContinuousLinearEquiv.apply_symm_apply]

theorem normalized_rank {u : Params k} {i : Labels k} (hi : evalVector B e u i ≠ 0) :
    Function.Injective (fderiv ℝ (normalizedAt hB e i) u) := by
  have hn : act B (normalizedAt hB e i u) (Chart.pivot e) ≠ 0 := by
    rw [normalized_eq,act_smul,Pi.smul_apply,smul_eq_mul]
    have h : act B (evalVector B e u) (Chart.pivot e) = 1 := act_one hB e _
    rw [h,mul_one]
    exact inv_ne_zero hi
  apply injective_derivative (g := readBack B e) (analytic_normalized hB e hi).differentiableAt
  · exact ((reorder k ℝ).toContinuousLinearMap.differentiableAt.comp (normalizedAt hB e i u)
      (analytic_ratios e hn).differentiableAt)
  · exact ((analytic_vector B e u i).continuousAt.eventually_ne hi).mono
      fun _ hx => readBack_eq hB e hx

theorem immersion (u : Params k) : ImmersionAt (parametrization hB e) u := by
  have hn : evalVector B e u ≠ 0 := toVector_ne hB e _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨i,?_,(analytic_normalized hB e hi).contDiffAt,normalized_rank hB e hi⟩
  rw [parametrization,planeAt,mk_mem_affineOpen_iff]
  exact hi

end Boundary.Projective.Orient
