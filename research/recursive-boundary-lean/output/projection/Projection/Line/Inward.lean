import Projection.Line.Orientation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Signs of all inward collars of the segment

At either endpoint the vanishing local coordinate has positive derivative
in the inward direction. At infinity the increasing coordinate is its
reciprocal, whose derivative has the opposite sign.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Filter Topology Projective Projectivization
open scoped ContDiff

abbrev EndChart (i : Fin 2) := Collar 0 univ segment (vertex i) (piece univ segment (vertex i))

def endSign (i : Fin 2) : ℤˣ := if i = 0 then 1 else -1

theorem endSign_cast (i : Fin 2) : ((endSign i : ℤ) : ℂ) = sign i := by
  fin_cases i <;> simp [endSign,sign]

variable {i : Fin 2}

theorem origin (c : EndChart i) : c.param 0 = axis ℝ i := by
  have h := c.on_child (x := 0) (show face 0 ∈ c.U by rw [face_zero];exact c.center)
  rw [Function.comp_apply,face_zero,endpoint_inside] at h
  exact h

theorem pivot_smooth (c : EndChart i) :
    ContDiffAt ℝ ∞ (affine i ∘ c.param) 0 ∧
      Function.Injective (fderiv ℝ (affine i ∘ c.param) 0) := by
  obtain ⟨j,hj,hd,hi⟩ := c.smooth 0 c.center
  rw [origin c] at hj
  rcases either i j with he|he
  · subst j
    exact ⟨hd,hi⟩
  · exact (axis_notMem i (he ▸ hj)).elim

theorem pivot_near (c : EndChart i) : ∀ᶠ u in 𝓝 0, c.param u ∈ affineOpen i := by
  have hc := (contDiffAt_pi.mp (pivot_smooth c).1 i).continuousAt
  have he : (affine i ∘ c.param) 0 i ≠ 0 := by
    rw [Function.comp_apply,origin c,affine_self (axis_mem i)]
    exact one_ne_zero
  filter_upwards [hc.eventually_ne he] with u hu h
  exact hu (by simp [affine,show (c.param u).rep i = 0 from h])

theorem coord_smooth (c : EndChart i) : ContDiffAt ℝ ∞ (coord i ∘ c.param) 0 :=
  contDiffAt_pi.mp (pivot_smooth c).1 (other i)

theorem inward_smooth (c : EndChart i) : ContDiffAt ℝ ∞ (localParameter i c.param) 0 :=
  (coord_smooth c).comp (f := vec) (g := coord i ∘ c.param) (0 : ℝ) (analytic_vec (0 : ℝ)).contDiffAt

theorem inward_positive (c : EndChart i) : 0 < deriv (localParameter i c.param) 0 := by
  let f := localParameter i c.param
  have h0 : f 0 = 0 := by rw [show f 0 = coord i (c.param 0) from rfl,origin,axis_coord]
  have hn : deriv f 0 ≠ 0 := localParameter_ne (pivot_near c)
    ((pivot_smooth c).1.differentiableAt (by simp)) (pivot_smooth c).2
  have hd : DifferentiableAt ℝ f 0 := (inward_smooth c).differentiableAt (by simp)
  apply lt_of_le_of_ne _ hn.symm
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), vec t ∈ c.U :=
    continuous_vec.continuousAt.eventually (c.isOpen.eventually_mem c.center)
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  have pos : 0 < t := hp
  rw [zero_add,h0,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr pos.le)
    ((segment_iff i _).mp (c.region ⟨ht,pos.le⟩))

theorem eventually_signed (c : EndChart i) :
    ∀ᶠ u in 𝓝[innerSide 0] 0, HasSign increasing c.param u (endSign i) := by
  have hc : ContinuousAt (deriv (localParameter i c.param)) 0 :=
    ((inward_smooth c).derivWithin (m := 0) (by simp)).continuousAt
  have hpos : ∀ᶠ u : V ℝ in 𝓝 0, 0 < deriv (localParameter i c.param) (u 0) :=
    (show ContinuousAt (fun u : V ℝ => u 0) 0 from (continuous_apply _).continuousAt).eventually
      (hc.eventually (lt_mem_nhds (inward_positive c)))
  have hopen : IsOpen (innerSide 0) := isOpen_lt continuous_const (continuous_apply (Fin.last 0))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.isOpen.mem_nhds c.center),self_mem_nhdsWithin,
    hpos.filter_mono nhdsWithin_le_nhds] with u hu hs hd
  have hv := (c.isOpen.inter hopen).eventually_mem (show u ∈ c.U ∩ innerSide 0 from ⟨hu,hs⟩)
  have hm : ∀ᶠ v in 𝓝 u, c.param v ∈ M := hv.mono fun _ h => c.positive h
  have hsm (k : Fin 2) : ContDiffAt ℝ ∞ (coord k ∘ c.param) u := by
    obtain ⟨j,hj,hg,_⟩ := c.smooth u hu
    have h : ContDiffAt ℝ ∞ (coord j ∘ c.param) u := contDiffAt_pi.mp hg (other j)
    rcases either j k with he|he <;> subst k
    · exact h
    · rw [show coord (other j) ∘ c.param = (coord j ∘ c.param)⁻¹ from funext fun _ => coord_other _ _]
      exact h.inv ((inside_iff j _).mp hm.self_of_nhds).ne'
  apply (sign_iff hm).mpr
  refine ⟨hsm 0,?_⟩
  have hne : localParameter i c.param (u 0) ≠ 0 := by
    rw [localParameter,vec_zero_apply]
    exact ((inside_iff i _).mp hm.self_of_nhds).ne'
  have hs' : DifferentiableAt ℝ (localParameter i c.param) (u 0) := by
    have hh : DifferentiableAt ℝ (coord i ∘ c.param) (vec (u 0)) := by
      rw [vec_zero_apply]
      exact (hsm i).differentiableAt (by simp)
    exact hh.comp _ (analytic_vec _).differentiableAt
  rcases either 0 i with heq|heq <;> subst i
  · simpa [endSign] using hd
  · change 0 < ((endSign 1 : ℤ) : ℝ) * deriv (localParameter 0 c.param) (u 0)
    change DifferentiableAt ℝ (localParameter 1 c.param) (u 0) at hs'
    change localParameter 1 c.param (u 0) ≠ 0 at hne
    have he : localParameter 0 c.param = fun t => (localParameter 1 c.param t)⁻¹ :=
      funext fun _ => coord_other 1 _
    rw [he,deriv_fun_inv'' hs' hne]
    simpa [endSign,neg_div] using div_pos hd (sq_pos_of_ne_zero hne)

end Boundary.Canonical.Line
