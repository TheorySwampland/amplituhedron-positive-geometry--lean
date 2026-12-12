import Projection.Line.Inward

/-!
# The two signed points induced by the interval

A collar exists at each end. All collars give the same sign. In particular
the orientation test at a vertex is nonvacuous.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Filter Projective
open scoped ContDiff

abbrev endSet (i : Fin 2) := inside (vertex i) (piece univ segment (vertex i))

theorem end_mem (i : Fin 2) : axis ℝ i ∈ endSet i := by
  rw [endSet,endpoint_inside]
  rfl

theorem open_restrict {f : V ℝ → P ℝ} {A : Set (V ℝ)} {B : Set (P ℝ)}
    (ho : IsOpenEmbedding f) (he : A = f ⁻¹' B) (h : MapsTo f A B) :
    IsOpenEmbedding (h.restrict f A B) := by
  subst A
  exact ho.restrictPreimage B

def explicitCollar (i : Fin 2) : EndChart i where
  U := univ
  isOpen := isOpen_univ
  center := mem_univ _
  param := param i
  smooth u _ := real_param i u
  region := fun u hu => (param_segment i u).mpr hu.2
  chart := by
    apply open_restrict (param_open i)
    ext u
    exact (and_iff_right (mem_univ u)).trans (param_segment i u).symm
  positive := fun u hu => (inside_iff i _).mpr (by rw [coord_param];exact hu.2)
  on_boundary := by
    intro u _
    rw [Function.comp_apply,Subsingleton.elim u 0,face_zero]
    exact axis_boundary i
  on_child := by
    intro u _
    rw [Function.comp_apply,Subsingleton.elim u 0,face_zero]
    exact end_mem i
  flat := by
    let _ := Classical.choice (endpoint_unique i)
    exact ⟨IsEmbedding.of_subsingleton _,isOpen_discrete _⟩

theorem innerSide_neBot : NeBot (𝓝[innerSide 0] 0) := by
  have ht : Tendsto vec (𝓝[>] (0 : ℝ)) (𝓝[innerSide 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_vec.continuousAt.continuousWithinAt,
      self_mem_nhdsWithin⟩
  exact ht.neBot

theorem unique_sign {d : ℕ} {A : Set (P ℝ)} {o : Oriented d A}
    {g : Parameter ℝ d → P ℝ} {u : Parameter ℝ d} {a b : ℤˣ}
    (ha : HasSign o g u a) (hb : HasSign o g u b) : a = b := by
  obtain ⟨_,hm,h⟩ := ha
  obtain ⟨_,_,h'⟩ := hb
  let x : A := ⟨g u,hm⟩
  have h₁ := (h x (o.charts.mem_chart_source x)).2
  have h₂ := (h' x (o.charts.mem_chart_source x)).2
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> first | rfl | (norm_num at h₁ h₂;linarith)

theorem compare_sign (a b : ℤˣ) :
    0 < ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) ↔ ((b : ℤ) : ℂ) = ((a : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> norm_num

theorem zero_sign {A : Set (P ℝ)} [Subsingleton A] (o : Oriented 0 A)
    (g : Parameter ℝ 0 → P ℝ) (hg : g 0 ∈ A) (ε : ℤˣ) :
    HasSign o g 0 ε ↔ pointSign o ⟨g 0,hg⟩ = ((ε : ℤ) : ℂ) := by
  let x : A := ⟨g 0,hg⟩
  constructor
  · rintro ⟨_,_,h⟩
    have ht := (h x (o.charts.mem_chart_source x)).2
    rw [ContinuousLinearMap.det,LinearMap.det_eq_one_of_subsingleton,mul_one] at ht
    exact (compare_sign ε _).mp ht
  · intro he
    refine ⟨Eventually.of_forall fun u => by rw [Subsingleton.elim u 0];exact hg,hg,?_⟩
    intro p _
    rw [Subsingleton.elim p x]
    constructor
    · rw [show inChart o x g = fun _ => 0 from Subsingleton.elim _ _]
      exact contDiffAt_const
    · rw [ContinuousLinearMap.det,LinearMap.det_eq_one_of_subsingleton,mul_one]
      exact (compare_sign ε _).mpr he

theorem induced_iff (i : Fin 2) (b : Oriented 0 (endSet i)) :
    Induced increasing b ↔ ∀ x, pointSign b x = sign i := by
  let _ := Classical.choice (endpoint_unique i)
  have hc (c : EndChart i) : (c.param ∘ face) 0 ∈ endSet i := by
    rw [Function.comp_apply,face_zero,origin c]
    exact end_mem i
  constructor
  · intro h x
    let c := explicitCollar i
    obtain ⟨ε,hs,he⟩ := h c
    let _ := innerSide_neBot
    obtain ⟨_,h₁,h₂⟩ := (hs.and (eventually_signed c)).exists
    have hz := (zero_sign b _ (hc c) _).mp he
    rw [unique_sign h₁ h₂,endSign_cast] at hz
    exact (congrArg (pointSign b) (Subsingleton.elim _ _)).trans hz
  · intro h c
    refine ⟨endSign i,eventually_signed c,(zero_sign b _ (hc c) _).mpr ?_⟩
    rw [h,endSign_cast]

theorem exists_induced (i : Fin 2) : ∃ b : Oriented 0 (endSet i), Induced increasing b := by
  let _ := Classical.choice (endpoint_unique i)
  by_cases h : i = 0
  · exact ⟨orientPoint _,(induced_iff i _).mpr fun x => by rw [orientPoint_positive,sign,ite_eq_left h]⟩
  · exact ⟨(orientPoint _).reverse,(induced_iff i _).mpr fun x => by rw [orientPoint_negative,sign,ite_eq_right h]⟩

end Boundary.Canonical.Line
