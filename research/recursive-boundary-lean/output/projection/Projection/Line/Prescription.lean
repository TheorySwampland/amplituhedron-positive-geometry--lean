import Projection.Line.Induced

/-!
# All boundary conditions on the segment

The logarithmic differential has the prescribed oriented children.
Conversely, the prescription for an arbitrary candidate forces precisely
the two indicated values of the extended logarithmic coefficients.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Filter Topology Projective

abbrev Differential := TopForm (Fin 2) 1
abbrev Formula := Expression 1 (univ : Set (P ℂ))
abbrev Form := RationalForm 1 (univ : Set (P ℂ))

theorem induced_canonical (normal : Bool) (i : Fin 2)
    (b : Oriented 0 (endSet i)) (hb : Induced increasing b) :
    IsCanonical normal 0 (vertex i) (piece univ segment (vertex i)) b (form (endpoint i)) := by
  have ha (T : Set (P ℝ)) (he : T = {axis ℝ i}) (o : Oriented 0 (inside (vertex i) T))
      (ho : ∀ x, pointSign o x = sign i) :
      IsCanonical normal 0 (vertex i) T o (form (endpoint i)) := by
    subst T
    have hx : axis ℝ i ∈ inside (vertex i) {axis ℝ i} := by rw [vertex,point_inside];rfl
    have h := point_canonical normal (axis ℝ i) o ⟨_,hx⟩
    exact (congrArg (fun z => IsCanonical normal 0 (vertex i) {axis ℝ i} o
      (form (pointExpression (axis ℝ i) z))) (ho ⟨_,hx⟩)).mp h
  exact ha _ (piece_vertex i) b ((induced_iff i b).mp hb)

theorem dlog_prescribed (normal : Bool) :
    Prescribed (IsCanonical normal 0) increasing (form dlogExpression) := by
  refine ⟨dlogExpression,rfl,dlog_nonzero,interval_no_other_poles,?_⟩
  intro Y hy
  obtain ⟨i,rfl⟩ := (divisor_iff _).mp hy
  obtain ⟨b,hb⟩ := exists_induced i
  exact ⟨b,endpoint i,hb,induced_canonical normal i b hb,real_axis_residue i⟩

def Spec (a : Differential) : Prop :=
  NoOtherPoles a univ segment ∧
    ∀ i, ∃ f, LogCoefficient a (atAxis i) f ∧ f 0 = sign i

theorem expression_value {normal : Bool} {Y : Set (P ℂ)} {T : Set (P ℝ)}
    {o : Oriented 0 (inside Y T)} {e : Expression 0 Y} (h : IsCanonical normal 0 Y T o (form e))
    {s : ℂ} (hs : ∀ x, pointSign o x = s) (c : HolChart 0 Y) (hu : 0 ∈ c.chart.target) :
    e.val.pull c.point 0 = s := by
  obtain ⟨x,a,he,_,ha⟩ := h.2.2.2
  obtain ⟨D,hd,_,hc⟩ := (form_eq_iff _ _).mp he
  obtain ⟨p,hp⟩ := hd.nonempty h.geometry.irreducible.1
  have hD : c.point 0 ∈ D := by
    have ht : c.point 0 = p := h.2.1 (c.chart.symm 0).property (hd.subset hp)
    rwa [ht]
  exact (hc c 0 hu hD).symm.trans (((ha c 0 hu).2).trans (hs x))

theorem expression_residue {a : Differential} {e : TopForm (Fin 2) 0} {Y : Set (P ℂ)}
    (i : Fin 2) (hy : Y = {axis ℂ i}) (hr : Residue a e univ Y)
    (he : ∀ c : HolChart 0 Y, 0 ∈ c.chart.target → e.pull c.point 0 = sign i) :
    ∃ f, LogCoefficient a (atAxis i) f ∧ f 0 = sign i := by
  subst Y
  obtain ⟨D,hd,⟨p,hp⟩,hc⟩ := hr
  have hpt : axis ℂ i ∈ D := (show p = axis ℂ i from hd.subset hp) ▸ hp
  obtain ⟨f,hf,_,hs⟩ := (hc _ hpt).2 (atAxis i)
  have hu := hs.self_of_nhds.2
  rw [face_zero,he _ (atAxis i).child_open] at hu
  exact ⟨f,hf,hu⟩

theorem spec_of_prescribed {normal : Bool} {ω : Form}
    (h : Prescribed (IsCanonical normal 0) increasing ω) :
    ∃ a : Formula, form a = ω ∧ Spec a.val := by
  obtain ⟨a,he,_,hn,hc⟩ := h
  refine ⟨a,he,hn,fun i => ?_⟩
  obtain ⟨b,e,hb,hf,hr⟩ := hc _ (vertex_divisor i)
  exact expression_residue i (vertex_eq i) hr
    (expression_value hf ((induced_iff i _).mp hb))

end Boundary.Canonical.Line
