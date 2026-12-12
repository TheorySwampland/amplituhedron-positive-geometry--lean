import Projection.Line.Dlog

/-!
# Residues at the two endpoints, in every allowed coordinate

For the local parameter a(z), divide by its analytic divided difference
at zero. The extension has value +1 in the first chart and -1 in the
second. No restriction to linear changes of parameter is made.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Filter Topology Projective

def extension (i : Fin 2) (a : ℂ → ℂ) (u : V ℂ) : ℂ :=
  sign i * (deriv a (u 0) / dslope a 0 (u 0))

theorem extension_analytic (i : Fin 2) {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hd : deriv a 0 ≠ 0) :
    AnalyticAt ℂ (extension i a) 0 := by
  have hz : dslope a 0 0 ≠ 0 := by rwa [dslope_same]
  have h := (ha.deriv.div (ha.dslope 0) hz)
  let L : V ℂ →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hL := h.comp_of_eq (L.analyticAt 0) (show 0 = L 0 from rfl)
  exact AnalyticAt.mul (f := fun _ => sign i) analyticAt_const hL

theorem extension_value (i : Fin 2) {a : ℂ → ℂ} (hd : deriv a 0 ≠ 0) :
    extension i a 0 = sign i := by
  simp [extension,dslope_same,div_self hd]

theorem extension_formula (i : Fin 2) {a : ℂ → ℂ} (ha : a 0 = 0)
    (z : ℂ) (hz : a z ≠ 0) :
    extension i a (vec z) = z * (sign i * (deriv a z / a z)) := by
  have he : z * dslope a 0 z = a z := by simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope_of_zero ha z
  have hn := mul_ne_zero_iff.mp (he.trans_ne hz)
  rw [extension,vec_apply,← he]
  field_simp [hn.1,hn.2]

theorem coefficient_at_axis (i : Fin 2) (c : Adapted 0 univ {axis ℂ i} (axis ℂ i)) :
    ∃ f, LogCoefficient dlog c f ∧ f 0 = sign i := by
  obtain ⟨ha,h0,hd⟩ := center_parameter c.parent_open c.above
  refine ⟨_,⟨extension_analytic i ha hd,?_⟩,extension_value i hd⟩
  filter_upwards [c.parent.chart.open_target.mem_nhds c.parent_open] with u hu hx
  obtain ⟨z,rfl⟩ : ∃ z, vec z = u := ⟨u 0,vec_zero_apply u⟩
  rw [dlog_local i hu hx,vec_apply]
  exact extension_formula i h0 z ((dlog_domain_iff i _).mp hx).2

def endpoint (i : Fin 2) := pointExpression (axis ℝ i) (sign i)

theorem simple_at_axis (i : Fin 2) (c : Adapted 0 univ {axis ℂ i} (axis ℂ i)) :
    SimpleAt dlog (endpoint i).val c := by
  obtain ⟨f,hf,he⟩ := coefficient_at_axis i c
  refine ⟨f,hf,he.trans_ne (sign_ne_zero i),Eventually.of_forall fun v => ?_⟩
  rw [Subsingleton.elim v 0,face_zero,c.below,he,endpoint,pointExpression_pull]
  exact ⟨axis_inclusion i ▸ pointExpression_domain _ _,rfl⟩

theorem axis_residue (i : Fin 2) :
    Residue dlog (endpoint i).val univ {axis ℂ i} := by
  have hd : DenseOpen {axis ℂ i} {axis ℂ i} := by
    rw [← axis_inclusion]
    let _ : TopologicalSpace (CLine (Fin 2)) := zariski _
    exact ⟨⟨univ,isOpen_univ,(inter_univ _).symm⟩,
      (closed_of_real_equations (point_defined _)).closure_eq⟩
  refine ⟨_,hd,singleton_nonempty _,?_⟩
  rintro p (rfl : p = _)
  exact ⟨⟨atAxis i⟩,simple_at_axis i⟩

theorem real_axis_residue (i : Fin 2) :
    Residue dlog (endpoint i).val univ {Projective.inclusion (axis ℝ i)} := by
  exact (congrArg (fun p => Residue dlog (endpoint i).val univ {p})
    (axis_inclusion i)).mpr (axis_residue i)

end Boundary.Canonical.Line
