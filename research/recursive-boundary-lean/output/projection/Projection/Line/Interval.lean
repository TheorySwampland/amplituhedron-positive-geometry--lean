import Projection.Line.Extension
import Mathlib.Analysis.Complex.Liouville

/-!
# A complete positive-dimensional test of the recursive definition

For the interval [0,∞] in the real projective line, the canonical
differential in the increasing direction is dt/t. After multiplying by t
any competing differential gives an entire coefficient. Its reciprocal
chart forces limit one at infinity, hence it is identically one.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Filter Topology Projective

theorem unique_dlog {a : Formula} (ha : Spec a.val) : form a = form dlogExpression := by
  obtain ⟨f,hf,_,he⟩ := entire ha 0
  obtain ⟨g,hg,h0,hg'⟩ := entire ha 1
  have ht : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hlim : Tendsto (fun z : ℂ => -g z⁻¹) (cocompact ℂ) (𝓝 1) := by
    have hp := ((hg.continuous.continuousAt (x := 0)).tendsto.comp
      (ht.mono_right nhdsWithin_le_nhds)).neg
    rw [h0,sign_one,neg_neg] at hp
    exact hp
  have hle : (fun z : ℂ => -g z⁻¹) =ᶠ[cocompact ℂ] f := by
    filter_upwards [ht.eventually (generic_scalar a 1 0),ht.eventually self_mem_nhdsWithin]
      with z h₁ h₂
    have hn : z ≠ 0 := fun h => h₂ (by rw [h,inv_zero];rfl)
    have hm : scalar 0 z ∈ a.val.domain := (scalar_swap hn) ▸ h₁
    rw [hg' _ h₁,he _ hm,log_swap a.val hn hm]
  have hfull := hf.apply_eq_of_tendsto_cocompact (c := 1)
  exact eq_of_value fun z _ hm => (he z hm).symm.trans (hfull z (hlim.congr' hle))

theorem interval_canonical (normal : Bool) :
    IsCanonical normal 1 univ segment increasing (form dlogExpression) := by
  refine ⟨segment_geometry normal,dlog_prescribed normal,?_⟩
  intro η hη
  obtain ⟨a,rfl,ha⟩ := spec_of_prescribed hη
  exact unique_dlog ha

theorem interval_reversed (normal : Bool) :
    IsCanonical normal 1 univ segment increasing.reverse (opposite (form dlogExpression)) :=
  (interval_canonical normal).reverse

theorem interval_positive (normal : Bool) :
    PositiveGeometry normal 1 univ segment :=
  ⟨increasing,_,interval_canonical normal⟩

end Boundary.Canonical.Line
