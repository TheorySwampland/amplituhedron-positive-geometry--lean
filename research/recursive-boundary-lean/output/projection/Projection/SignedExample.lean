import Projection.PointChart

/-!
# Positive geometries of dimension zero in arbitrary projective space

Every real projective point supports both orientations. Constant
expressions give the prescribed forms. They have distinct rational classes,
and the construction works with the normality condition in force.
-/

noncomputable section

namespace Boundary.Canonical

open Set Topology Filter Projective Projectivization MvPolynomial

variable {ι : Type} [Fintype ι]

def constantForm (i : ι) (a : ℂ) : TopForm ι 0 := ⟨i,fun _ => C a,1⟩

theorem constant_pull (i : ι) (a : ℂ) (g : Parameter ℂ 0 → CLine ι) (u : Parameter ℂ 0) :
    (constantForm i a).pull g u = a := by
  simp [TopForm.pull,TopForm.coefficient,constantForm,
    ContinuousLinearMap.det,LinearMap.det_eq_one_of_subsingleton]

theorem constant_rational (p : RLine ι) (a : ℂ) {i : ι} (hi : Projective.inclusion p ∈ affineOpen i) :
    (constantForm i a).RationalOn {Projective.inclusion p} := by
  have hs : {Projective.inclusion p} ⊆ (constantForm i a).domain := by
    refine singleton_subset_iff.mpr ⟨hi,?_⟩
    simp [constantForm]
  constructor
  · rw [inter_eq_self_of_subset_left hs]
    let _ : TopologicalSpace (CLine ι) := zariski ι
    exact ⟨⟨univ,isOpen_univ,(inter_univ _).symm⟩,(closed_of_real_equations (point_defined p)).closure_eq⟩
  · exact fun c u _ => (Eventually.of_forall fun v => hs (c.chart.symm v).property).frequently

def pointExpression (p : RLine ι) (a : ℂ) : Expression 0 {Projective.inclusion p} :=
  ⟨constantForm (exists_mem_affineOpen (Projective.inclusion p)).choose a,constant_rational p a (exists_mem_affineOpen (Projective.inclusion p)).choose_spec⟩

theorem pointExpression_domain (p : RLine ι) (a : ℂ) :
    Projective.inclusion p ∈ (pointExpression p a).val.domain :=
  ⟨(exists_mem_affineOpen (Projective.inclusion p)).choose_spec,by simp [pointExpression,constantForm]⟩

theorem pointExpression_pull (p : RLine ι) (a : ℂ)
    (g : Parameter ℂ 0 → CLine ι) (u : Parameter ℂ 0) :
    (pointExpression p a).val.pull g u = a :=
  constant_pull (exists_mem_affineOpen (Projective.inclusion p)).choose a g u

theorem pointForm_injective (p : RLine ι) : Function.Injective (fun a => form (pointExpression p a)) := by
  intro a b h
  obtain ⟨D,hd,_,he⟩ := (form_eq_iff _ _).mp h
  obtain ⟨x,hx⟩ := hd.nonempty (singleton_nonempty _)
  obtain rfl : x = Projective.inclusion p := hd.subset hx
  let c := pointChart (Projective.inclusion p)
  have he' := he c 0 (mem_univ _) (by rw [show c.point 0 = Projective.inclusion p from (c.chart.symm 0).property];exact hx)
  rwa [pointExpression_pull,pointExpression_pull] at he'

theorem point_canonical (normal : Bool) (p : RLine ι)
    (o : Oriented 0 (inside {Projective.inclusion p} {p})) (x : inside {Projective.inclusion p} {p}) :
    IsCanonical normal 0 {Projective.inclusion p} {p} o (form (pointExpression p (pointSign o x))) := by
  let a := pointSign o x
  have hn : a ≠ 0 := by
    rcases pointSign_cases o x with h|h <;> simp [a,h]
  have hd (c : HolChart 0 {Projective.inclusion p}) (u : Parameter ℂ 0) :
      c.point u ∈ (pointExpression p a).val.domain := by
    rw [show c.point u = Projective.inclusion p from (c.chart.symm u).property]
    exact pointExpression_domain _ _
  refine ⟨point_geometry normal p,subsingleton_singleton,(real_point p).symm,
    x,pointExpression p a,rfl,?_,fun c u _ => ⟨hd c u,pointExpression_pull _ _ _ _⟩⟩
  let c := pointChart (Projective.inclusion p)
  exact ⟨c,0,mem_univ _,hd c 0,by rw [pointExpression_pull];exact hn⟩

theorem both_point_orientations (normal : Bool) (p : RLine ι) :
    ∃ o : Oriented 0 (inside {Projective.inclusion p} {p}),
      IsCanonical normal 0 {Projective.inclusion p} {p} o (form (pointExpression p 1)) ∧
      IsCanonical normal 0 {Projective.inclusion p} {p} o.reverse (form (pointExpression p (-1))) ∧
      form (pointExpression p 1) ≠ form (pointExpression p (-1)) := by
  let M := inside {Projective.inclusion p} {p}
  let _ : Unique M := by unfold M;rw [point_inside];infer_instance
  let x : M := default
  let o := orientPoint M
  have hp := point_canonical normal p o x
  have hn := point_canonical normal p o.reverse x
  rw [show pointSign o x = 1 from orientPoint_positive M x] at hp
  rw [show pointSign o.reverse x = -1 from orientPoint_negative M x] at hn
  exact ⟨o,hp,hn,(pointForm_injective p).ne (by norm_num : (1 : ℂ) ≠ -1)⟩

theorem positive_point (normal : Bool) (p : RLine ι) :
    PositiveGeometry normal 0 {Projective.inclusion p} {p} := by
  obtain ⟨o,h,_⟩ := both_point_orientations normal p
  exact ⟨o,_,h⟩

end Boundary.Canonical
