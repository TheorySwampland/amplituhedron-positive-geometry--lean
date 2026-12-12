import Projection.Line.Change

/-!
# The analytic extension of z times the local coefficient

On the projective line all proper algebraic exceptional sets are finite.
Each local analytic extension is unique by continuity. The local choices
therefore give a single entire function.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Filter Topology Projective

variable {a : Formula} {z : ℂ} {i : Fin 2}

theorem generic_scalar (a : Formula) (i : Fin 2) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, scalar i w ∈ a.val.domain := by
  have h : Tendsto vec (𝓝[≠] z) (𝓝[≠] (vec z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_vec.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => ht (congrFun he 0)
  exact (h.eventually (chart_generic (c := chart i) (chart_target i _) a.property.1)).mono
    fun _ hv => hv.2

def Extends (a : Formula) (i : Fin 2) (z : ℂ) (g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ g z ∧
    ∀ᶠ t in 𝓝 z, scalar i t ∈ a.val.domain → g t = t * value a.val i t

theorem at_zero (ha : Spec a.val) (i : Fin 2) : ∃ g, Extends a i 0 g ∧ g 0 = sign i := by
  obtain ⟨f,⟨hf,he⟩,h0⟩ := ha.2 i
  have hA : AnalyticAt ℂ (f ∘ vec) (0 : ℂ) := hf.comp_of_eq (analytic_vec 0) rfl
  have hB := (show ContinuousAt vec (0 : ℂ) from continuous_vec.continuousAt).eventually he
  exact ⟨f ∘ vec,⟨hA,hB⟩,h0⟩

theorem regular_away (ha : Spec a.val) (i : Fin 2) (hz : z ≠ 0) :
    RegularAt a.val univ (scalar i z) := by
  refine ha.1 _ (smooth _) (fun Y hy => ?_)
  obtain ⟨j,rfl⟩ := (divisor_iff _).mp hy
  rw [vertex_eq]
  have hm := (dlog_missing _).mp ((param_domain i (vec z)).mpr hz)
  fin_cases j
  · exact hm.1
  · exact hm.2

theorem exists_extension (ha : Spec a.val) (i : Fin 2) (z : ℂ) : ∃ g, Extends a i z g := by
  by_cases hz : z = 0
  · subst z
    exact (at_zero ha i).imp fun _ h => h.1
  obtain ⟨g,hg,he⟩ := regular_away ha i hz (chart i) (vec z) (chart_target _ _) rfl
  refine ⟨fun t => t * g (vec t),analyticAt_id.mul (hg.comp (analytic_vec _)),?_⟩
  have h := (show ContinuousAt vec z from continuous_vec.continuousAt).eventually he
  exact h.mono fun t ht hd => congrArg (t * ·) (ht hd)

theorem Extends.unique {f g : ℂ → ℂ} (hf : Extends a i z f) (hg : Extends a i z g) :
    f z = g z := by
  by_contra hn
  have hu := (hf.1.continuousAt.ne_iff_eventually_ne hg.1.continuousAt).mp hn
  obtain ⟨w,hw,h1,h2,h3⟩ := (((generic_scalar a i z).frequently.filter_mono
    nhdsWithin_le_nhds).and_eventually (hf.2.and (hg.2.and hu))).exists
  exact h3 ((h1 hw).trans (h2 hw).symm)

theorem entire (ha : Spec a.val) (i : Fin 2) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = sign i ∧
      ∀ z, scalar i z ∈ a.val.domain → g z = z * value a.val i z := by
  choose f hf using exists_extension ha i
  let g := fun z => f z z
  have he (z : ℂ) : f z =ᶠ[𝓝 z] g := by
    filter_upwards [(hf z).1.eventually_analyticAt,(hf z).2.eventually_nhds] with w h₁ h₂
    exact Extends.unique (f := f z) (g := f w) ⟨h₁,h₂⟩ (hf w)
  obtain ⟨p,hp,h0⟩ := at_zero ha i
  exact ⟨g,fun z => ((hf z).1.congr (he z)).differentiableAt,
    ((hf 0).unique hp).trans h0,fun z => (hf z).2.self_of_nhds⟩

end Boundary.Canonical.Line
