import Projection.Line.Chart
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.DSlope

/-! # A scalar local parameter on the projective line -/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Filter Projective Projectivization

variable {K : Type} [NontriviallyNormedField K]

theorem det_one (L : V K →L[K] V K) : L.det = L (vec 1) 0 := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_fin_one]
  have he : (Pi.single 0 1 : V K) = vec 1 := by ext j;fin_cases j;simp
  change L (Pi.single 0 1) 0 = _
  rw [he]

theorem scalar_deriv {n : ℕ} {g : V K → Fin n → K} {t : K}
    (hg : DifferentiableAt K g (vec t)) (i : Fin n) :
    HasDerivAt (fun z => g (vec z) i) (fderiv K g (vec t) (vec 1) i) t := by
  have h := (hasFDerivAt_pi'.mp hg.hasFDerivAt) i
  exact h.comp_hasDerivAt t (deriv_vec _)

theorem det_deriv {g : V K → V K} {t : K} (hg : DifferentiableAt K g (vec t)) :
    (fderiv K g (vec t)).det = deriv (fun z => g (vec z) 0) t :=
  (det_one _).trans (scalar_deriv hg 0).deriv.symm

def localParameter (i : Fin 2) (g : V K → P K) (t : K) := coord i (g (vec t))

theorem localParameter_ne {i : Fin 2} {g : V K → P K} {t : K}
    (hp : ∀ᶠ u in 𝓝 (vec t), g u ∈ affineOpen i)
    (hd : DifferentiableAt K (affine i ∘ g) (vec t))
    (hinj : Function.Injective (fderiv K (affine i ∘ g) (vec t))) :
    deriv (localParameter i g) t ≠ 0 := by
  have he : (fun z => affine i (g (vec z)) i) =ᶠ[𝓝 t] fun _ => (1 : K) :=
    (continuous_vec.continuousAt.eventually hp).mono fun _ h => affine_self h
  have hz : fderiv K (affine i ∘ g) (vec t) (vec 1) i = 0 := by
    rw [← (scalar_deriv hd i).deriv]
    exact he.deriv_eq.trans (deriv_const _ _)
  intro h
  have hf : fderiv K (affine i ∘ g) (vec t) (vec 1) (other i) = 0 :=
    (scalar_deriv hd _).deriv.symm.trans h
  have hw : vec (1 : K) = 0 := by
    apply hinj
    rw [map_zero]
    funext j
    rcases either i j with hj|hj <;> subst j
    · exact hz
    · exact hf
  exact one_ne_zero (congrFun hw 0)

variable {i : Fin 2} {c : HolChart 1 (univ : Set (P ℂ))} {z : ℂ}

theorem analytic_local (hc : vec z ∈ c.chart.target) (hi : c.point (vec z) ∈ affineOpen i) :
    AnalyticAt ℂ (localParameter i c.point) z :=
  (c.analytic_coordinate hc hi (other i)).comp (analytic_vec z)

theorem center_pivot (hc : 0 ∈ c.chart.target) (he : c.point 0 = axis ℂ i) :
    c.pivot = i := by
  rcases either i c.pivot with h|h
  · exact h
  · have hm : c.point 0 ∈ affineOpen c.pivot := c.in_chart 0 hc
    rw [h,he] at hm
    exact (axis_notMem i hm).elim

theorem center_parameter (hc : 0 ∈ c.chart.target) (he : c.point 0 = axis ℂ i) :
    AnalyticAt ℂ (localParameter i c.point) 0 ∧ localParameter i c.point 0 = 0 ∧
      deriv (localParameter i c.point) 0 ≠ 0 := by
  have h := center_pivot hc he
  refine ⟨analytic_local hc (he.symm ▸ axis_mem i),by rw [localParameter,vec_zero,he,axis_coord],?_⟩
  rw [← h]
  exact localParameter_ne ((c.chart.open_target.eventually_mem hc).mono fun v hv => c.in_chart v hv)
    (c.analytic 0 hc).differentiableAt (c.immersion 0 hc)

end Boundary.Canonical.Line
