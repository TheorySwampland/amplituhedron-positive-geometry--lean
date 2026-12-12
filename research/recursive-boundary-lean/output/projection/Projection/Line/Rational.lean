import Projection.Line.Zariski
import Projection.Line.Residue

/-! # Dense domain, rationality and the two nonremovable poles of dt/t -/

noncomputable section

namespace Boundary.Canonical.Line

open Filter Topology Set Projective Projectivization

theorem cofinite_of_dense {D : Set (P ℂ)} (hd : DenseOpen univ D) : Dᶜ.Finite := by
  have h := hd.nonempty (singleton_nonempty (axis ℂ 0) |>.mono (subset_univ _))
  let _ : TopologicalSpace (P ℂ) := zariski _
  obtain ⟨⟨U,ho,rfl⟩,_⟩ := hd
  rw [univ_inter] at h ⊢
  exact proper_finite ho.isClosed_compl (fun he => h.elim fun x hx =>
    (show x ∈ Uᶜ from he.symm ▸ mem_univ x) hx)

theorem chart_avoids {c : HolChart 1 (univ : Set (P ℂ))} {u : V ℂ}
    (hu : u ∈ c.chart.target) (p : P ℂ) : ∀ᶠ v in 𝓝[≠] u, c.point v ≠ p := by
  by_cases h : c.point u = p
  · rw [← h]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.chart.open_target.mem_nhds hu),
      self_mem_nhdsWithin] with v hv hne he
    exact hne (c.chart.symm.injOn hv hu (Subtype.ext he))
  have hc : ContinuousAt c.point u :=
    continuous_subtypeVal.continuousAt.comp (c.chart.continuousAt_symm hu)
  exact (hc.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem chart_generic {c : HolChart 1 (univ : Set (P ℂ))} {u : V ℂ} {D : Set (P ℂ)}
    (hu : u ∈ c.chart.target) (hd : DenseOpen univ D) : ∀ᶠ v in 𝓝[≠] u, c.point v ∈ D := by
  have h : ∀ᶠ v in 𝓝[≠] u, ∀ p ∈ Dᶜ, c.point v ≠ p :=
    (cofinite_of_dense hd).eventually_all.mpr (fun p _ => chart_avoids hu p)
  exact h.mono fun v hv => Classical.byContradiction fun hx => hv _ hx rfl

theorem dlog_dense : DenseOpen univ dlog.domain := by
  let _ : TopologicalSpace (P ℂ) := zariski _
  apply dense_open_line
  · have he : dlog.domain = {axis ℂ 0}ᶜ ∩ {axis ℂ 1}ᶜ := Set.ext dlog_missing
    rw [he]
    exact (closed_singleton _).isOpen_compl.inter (closed_singleton _).isOpen_compl
  · exact ⟨param 0 (vec 1),(param_domain _ _).mpr one_ne_zero⟩

theorem dlog_rational : dlog.RationalOn univ := by
  refine ⟨by rw [univ_inter];exact dlog_dense,fun c u hu => ?_⟩
  exact (chart_generic (c := c) hu dlog_dense).frequently.filter_mono nhdsWithin_le_nhds

def dlogExpression : Expression 1 (univ : Set (P ℂ)) := ⟨dlog,dlog_rational⟩

theorem dlog_poles (x : P ℂ) :
    RegularAt dlog univ x ↔ x ≠ axis ℂ 0 ∧ x ≠ axis ℂ 1 := by
  rw [← dlog_missing]
  refine ⟨fun hr => ?_,TopForm.regular⟩
  rw [dlog_missing]
  constructor <;> rintro rfl
  · exact (simple_at_axis 0 (atAxis 0)).nonremovable dlog_rational hr
  · exact (simple_at_axis 1 (atAxis 1)).nonremovable dlog_rational hr

theorem signed_residues :
    dlog.RationalOn univ ∧ dlog.NonzeroOn univ ∧
    Residue dlog (pointExpression (axis ℝ 0) 1).val univ {axis ℂ 0} ∧
    Residue dlog (pointExpression (axis ℝ 1) (-1)).val univ {axis ℂ 1} :=
  ⟨dlog_rational,dlog_nonzero,axis_residue 0,axis_residue 1⟩

end Boundary.Canonical.Line
