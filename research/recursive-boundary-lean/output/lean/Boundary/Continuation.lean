import Boundary.Bichart
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Vanishing on real patches and prime complex ideals

On a real affine line, restriction of a rational function is a fraction of
polynomials. Its numerator extends across poles. This avoids any connectedness
assumption on the parameter domain or on the nonvanishing sets of the pivots.
-/

noncomputable section

open Filter Set Topology MvPolynomial

namespace Boundary.Affine

variable {ι κ : Type}

def segmentLine (x y : Point ι) (t : ℝ) : Point ι := fun i => x i + t * (y i - x i)

@[simp] theorem segmentLine_zero (x y : Point ι) : segmentLine x y 0 = x := by
  funext i
  simp [segmentLine]

@[simp] theorem segmentLine_one (x y : Point ι) : segmentLine x y 1 = y := by
  funext i
  simp [segmentLine]

theorem continuous_segmentLine (x y : Point ι) : Continuous (segmentLine x y) := by
  unfold segmentLine
  fun_prop

theorem RatOn.continue_zero {S : Set (Point ι)} {f : Point ι → ℝ} (hf : RatOn S f)
    {x y : Point ι} (hy : y ∈ S)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), segmentLine x y t ∈ S ∧ f (segmentLine x y t) = 0) :
    f y = 0 := by
  obtain ⟨p, q, hpq⟩ := hf
  let g := fun t => eval (segmentLine x y t) p
  have ha : AnalyticOnNhd ℝ g univ :=
    AnalyticOnNhd.aeval_mvPolynomial (f := segmentLine x y)
      (fun _ => analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const)) p
  have hg : g =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [h] with t ht
    have ht' := (hpq _ ht.1).2.symm.trans ht.2
    exact (div_eq_zero_iff.mp ht').resolve_right (hpq _ ht.1).1
  have hzero := congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const hg) 1
  dsimp only [g] at hzero
  rw [segmentLine_one] at hzero
  rw [(hpq y hy).2, hzero, zero_div]

/-- Restricting an arbitrary complex polynomial to real rational coordinates
gives a pair of real fractions, one per component. -/
theorem ratOn_complex_eval {S : Set (Point ι)} {f : Point ι → Point κ}
    (hf : ∀ i, RatOn S fun x => f x i) (p : Poly κ) :
    RatOn S (fun x => (eval (cx (f x)) p).re) ∧
    RatOn S (fun x => (eval (cx (f x)) p).im) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp only [eval_C]; exact ⟨.const _, .const _⟩
  | add a b ha hb =>
    simp only [map_add, Complex.add_re, Complex.add_im]
    exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  | mul_X a i ha =>
    simp only [map_mul, eval_X, cx, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    exact ⟨ha.1.mul (hf i), ha.2.mul (hf i)⟩

theorem continue_eval_zero {S : Set (Point ι)} {f : Point ι → Point κ}
    (hf : ∀ i, RatOn S fun x => f x i) (p : Poly κ) {x y : Point ι}
    (hy : y ∈ S) (h : ∀ᶠ t in 𝓝 (0 : ℝ), segmentLine x y t ∈ S ∧
      eval (cx (f (segmentLine x y t))) p = 0) :
    eval (cx (f y)) p = 0 := by
  obtain ⟨hr, hi⟩ := ratOn_complex_eval hf p
  apply Complex.ext
  · exact hr.continue_zero (x := x) hy <| h.mono fun t ht =>
      ⟨ht.1, congrArg Complex.re ht.2⟩
  · exact hi.continue_zero (x := x) hy <| h.mono fun t ht =>
      ⟨ht.1, congrArg Complex.im ht.2⟩

/-- The real points in the affine subspace through `b` obtained by freezing
a specified set of coordinates. -/
def slice (b : Point ι) (J : Finset ι) : Set (Point ι) :=
  {u | ∀ i ∈ J, u i = b i}

theorem segmentLine_mem_slice {b x y : Point ι} {J : Finset ι}
    (hx : x ∈ slice b J) (hy : y ∈ slice b J) (t : ℝ) :
    segmentLine x y t ∈ slice b J := by
  intro i hi
  simp [segmentLine, hx i hi, hy i hi]

theorem continuous_cx : Continuous (@cx ι) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

/-- Vanishing on any nonempty relatively open set of a parameter slice
determines the same complex equations as the entire rational image. -/
theorem equations_image_slice {U V : Set (Point ι)} {b : Point ι} {J : Finset ι}
    {f : Point ι → Point κ} (hf : ∀ i, RatOn U fun x => f x i)
    (hV : IsOpen V) (hVU : V ⊆ U) (h : (V ∩ slice b J).Nonempty) :
    equations (f '' (V ∩ slice b J)) = equations (f '' (U ∩ slice b J)) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨x, hx, hxJ⟩ := h
    refine mem_equations.mpr ?_
    rintro _ ⟨y, ⟨hy, hyJ⟩, rfl⟩
    apply continue_eval_zero hf p (x := x) hy
    have ht : Tendsto (segmentLine x y) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_segmentLine x y).tendsto 0
    filter_upwards [ht.eventually (hV.mem_nhds hx)] with t ht'
    exact ⟨hVU ht', mem_equations.mp hp _ ⟨_, ⟨ht', segmentLine_mem_slice hxJ hyJ t⟩, rfl⟩⟩
  · intro p hp
    refine mem_equations.mpr ?_
    rintro _ ⟨x, ⟨hx, hxJ⟩, rfl⟩
    exact mem_equations.mp hp _ ⟨x, ⟨hVU hx, hxJ⟩, rfl⟩

theorem prime_equations_image_slice {U : Set (Point ι)} {b : Point ι} (J : Finset ι)
    {f : Point ι → Point κ} (hU : IsOpen U) (hb : b ∈ U)
    (hf : ∀ i, RatOn U fun x => f x i) :
    (equations (f '' (U ∩ slice b J))).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : Poly κ) ∈ equations (f '' (U ∩ slice b J)) := htop.symm ▸ Submodule.mem_top
    have := mem_equations.mp h1 (f b) ⟨b, ⟨hb, fun _ _ => rfl⟩, rfl⟩
    simpa using this
  · intro p q hpq
    by_cases hp : p ∈ equations (f '' (U ∩ slice b J))
    · exact Or.inl hp
    right
    rw [mem_equations] at hp
    push Not at hp
    obtain ⟨_, ⟨x, ⟨hx, hxJ⟩, rfl⟩, hpx⟩ := hp
    have hfc : ContinuousOn f U := continuousOn_pi.mpr fun i => (hf i).continuousOn
    have hpc : ContinuousAt (fun y => eval (cx (f y)) p) x :=
      ((MvPolynomial.continuous_eval p).comp continuous_cx).continuousAt.comp
        (hfc.continuousAt (hU.mem_nhds hx))
    obtain ⟨V,hV,ho,hxV⟩ := eventually_nhds_iff.mp <|
      (show ∀ᶠ y in 𝓝 x, y ∈ U ∧ eval (cx (f y)) p ≠ 0 from
        (hU.eventually_mem hx).and (hpc.eventually_ne hpx))
    rw [← equations_image_slice (b := b) (J := J) hf ho (fun y hy => (hV y hy).1)
      ⟨x, hxV, hxJ⟩]
    refine mem_equations.mpr ?_
    rintro _ ⟨y, ⟨hy, hyJ⟩, rfl⟩
    have h := mem_equations.mp hpq (f y) ⟨y, ⟨(hV y hy).1, hyJ⟩, rfl⟩
    rw [map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (hV y hy).2

end Boundary.Affine
