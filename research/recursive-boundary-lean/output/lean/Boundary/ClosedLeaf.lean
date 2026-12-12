import Boundary.Reach
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# An open image with the fourth opening closed

For a variable fourth ratio, all three pairs of projected columns give
linear equations on the fourth weight. Compatibility of the third equation
with the first two is quadratic in the ratio. At the second frame in the
review this equation is exactly `64 * (1 - r^2) = 0`. The positive simple
root yields a continuous section over a neighborhood of the frame.
-/

noncomputable section

namespace Boundary.Reach

open Filter Topology

/-- Here `a = u + r • v`. No component of column 9 is added to column 8. -/
structure ClosedDecomposition (a : Leaf) (D : Columns) (W : Fin 4 → Vec)
    (x : Fin 3 → ℝ) : Prop where
  hW : ∀ i j, i < j → 0 < minor (W i) (W j)
  hfirst : ∀ i, 0 < W i 0
  hx : ∀ i, 0 < x i
  htail : 0 < minor (D 4) (D 5)
  col0 : D 0 = W 0 + a 0 • W 3
  col1 : D 1 = x 0 • W 0 + a 1 • W 3
  col2 : D 2 = W 1 + a 2 • W 3
  col3 : D 3 = x 1 • W 1 + a 3 • W 3
  col4 : D 4 = W 2 + a 4 • W 3
  col5 : D 5 = x 2 • W 2 + a 5 • W 3

def ClosedReachable (u v : Leaf) (D : Columns) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ W x, ClosedDecomposition (u + r • v) D W x

abbrev ClosedInput := (Leaf × Leaf) × Columns

def u₀ : Leaf := ![-7, 6, -5, 4, -3, 2]
def v₀ : Leaf := ![-6, 5, -4, 3, -2, 1]

/-- The rows of `W'` are `(1,1,1,1)` and `(0,1,2,4)`. -/
def W₁ : Fin 4 → Vec := ![![1, 0], ![1, 1], ![1, 2], ![1, 4]]
def D₁ : Columns :=
  ![![-12, -52], ![12, 44], ![-8, -35], ![8, 29], ![-4, -18], ![4, 14]]

def closedRef : ClosedInput := ((u₀, v₀), D₁)
def p₁ : Input := (a₀, D₁)

namespace Closed

/-- Polarized compatibility condition. Each pair contributes one row of
the augmented system for the fourth weight. -/
def mix (D : Columns) (u v : Leaf) : ℝ :=
  minor (D 0) (D 1) * minor (row 4 5 (u, D)) (row 2 3 (v, D)) -
  minor (D 2) (D 3) * minor (row 4 5 (u, D)) (row 0 1 (v, D)) -
  minor (D 4) (D 5) * minor (row 0 1 (u, D)) (row 2 3 (v, D))

def quad (p : ClosedInput) := mix p.2 p.1.2 p.1.2
def lin (p : ClosedInput) := mix p.2 p.1.1 p.1.2 + mix p.2 p.1.2 p.1.1
def constTerm (p : ClosedInput) := mix p.2 p.1.1 p.1.1
def disc (p : ClosedInput) := discrim (quad p) (lin p) (constTerm p)
def root (p : ClosedInput) := (-lin p - Real.sqrt (disc p)) / (2 * quad p)
def liftInput (p : ClosedInput) : Input := (p.1.1 + root p • p.1.2, p.2)

theorem row_add (i j : Fin 6) (u v : Leaf) (D : Columns) (r : ℝ) :
    row i j (u + r • v, D) = row i j (u, D) + r • row i j (v, D) := by
  funext k
  simp only [row, coeff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem mix_quad (p : ClosedInput) (r : ℝ) :
    mix p.2 (p.1.1 + r • p.1.2) (p.1.1 + r • p.1.2) =
      quad p * (r * r) + lin p * r + constTerm p := by
  simp only [quad, lin, constTerm, mix, row_add, minor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem compatible {p : ClosedInput} (ha : quad p ≠ 0) (hd : 0 ≤ disc p) :
    mix (liftInput p).2 (liftInput p).1 (liftInput p).1 = 0 := by
  unfold liftInput
  rw [mix_quad]
  exact (quadratic_eq_zero_iff ha (Real.mul_self_sqrt hd).symm (root p)).mpr (Or.inr rfl)

theorem solve_third {r s y : Vec} {b c d : ℝ} (h : minor r s ≠ 0)
    (he : b * minor y s - c * minor y r - d * minor r s = 0) :
    minor y (solve r s b c) = d := by
  simp only [solve, minor] at h he ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff h]
  linear_combination he

theorem third {p : Input} (hp : pivot p ≠ 0) (he : mix p.2 p.1 p.1 = 0) :
    minor (row 4 5 p) (last p) = rhs 4 5 p :=
  solve_third (r := row 0 1 p) (s := row 2 3 p) (y := row 4 5 p)
    (b := rhs 0 1 p) (c := rhs 2 3 p) (d := rhs 4 5 p) hp he

/-- All three slopes have the same form in this chart. -/
def slopes (p : Input) : Fin 3 → ℝ :=
  ![res 1 p 0 / res 0 p 0, res 3 p 0 / res 2 p 0, res 5 p 0 / res 4 p 0]

structure Ready (p : Input) : Prop where
  hpivot : 0 < pivot p
  hW : ∀ i j, i < j → 0 < minor (weights p i) (weights p j)
  hfirst : ∀ i, 0 < weights p i 0
  hx : ∀ i, 0 < slopes p i
  htail : 0 < minor (p.2 4) (p.2 5)

theorem decompose_closed {p : Input} (h : Ready p) (he : mix p.2 p.1 p.1 = 0) :
    ClosedDecomposition p.1 p.2 (weights p) (slopes p) := by
  have hlin := solve_spec (r := row 0 1 p) (s := row 2 3 p) h.hpivot.ne'
    (rhs 0 1 p) (rhs 2 3 p)
  refine ⟨h.hW, h.hfirst, h.hx, h.htail, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sub_add_cancel (p.2 0) (p.1 0 • last p)).symm
  · exact pair_eq (u := p.2 0) (v := p.2 1) (z := last p) (a := p.1 0) (b := p.1 1)
      (h.hfirst 0).ne' hlin.1
  · exact (sub_add_cancel (p.2 2) (p.1 2 • last p)).symm
  · exact pair_eq (u := p.2 2) (v := p.2 3) (z := last p) (a := p.1 2) (b := p.1 3)
      (h.hfirst 1).ne' hlin.2
  · exact (sub_add_cancel (p.2 4) (p.1 4 • last p)).symm
  · exact pair_eq (u := p.2 4) (v := p.2 5) (z := last p) (a := p.1 4) (b := p.1 5)
      (h.hfirst 2).ne' (third h.hpivot.ne' he)

theorem cont_slopes {p : Input} (h : Ready p) : ContinuousAt slopes p := by
  have hp := h.hpivot.ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (continuousAt_pi.mp (cont_res hp 1) 0).div
      (continuousAt_pi.mp (cont_res hp 0) 0) (h.hfirst 0).ne'
  · exact (continuousAt_pi.mp (cont_res hp 3) 0).div
      (continuousAt_pi.mp (cont_res hp 2) 0) (h.hfirst 1).ne'
  · exact (continuousAt_pi.mp (cont_res hp 5) 0).div
      (continuousAt_pi.mp (cont_res hp 4) 0) (h.hfirst 2).ne'

theorem eventually_ready {p : Input} (h : Ready p) : ∀ᶠ q in 𝓝 p, Ready q := by
  have hw := continuousAt_pi.mp (cont_weights h.hpivot.ne')
  have hm : ∀ᶠ q in 𝓝 p, ∀ i j, i < j → 0 < minor (weights q i) (weights q j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact (pos_near (cont_minor (hw i) (hw j)) (h.hW i j hij)).mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  have hfirst : ∀ᶠ q in 𝓝 p, ∀ i, 0 < weights q i 0 :=
    eventually_all.mpr fun i => pos_near (continuousAt_pi.mp (hw i) 0) (h.hfirst i)
  have hx : ∀ᶠ q in 𝓝 p, ∀ i, 0 < slopes q i :=
    eventually_all.mpr fun i => pos_near (continuousAt_pi.mp (cont_slopes h) i) (h.hx i)
  filter_upwards [pos_near cont_pivot h.hpivot, hm, hfirst, hx,
    pos_near (cont_minor (cont_D 4) (cont_D 5)) h.htail] with q hδ hm' hw' hx' hd
  exact ⟨hδ, hm', hw', hx', hd⟩

theorem cont_mix {p : ClosedInput} {u v : ClosedInput → Leaf}
    (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ContinuousAt (fun q => mix q.2 (u q) (v q)) p := by
  have hd : ContinuousAt (fun q : ClosedInput => q.2) p := continuousAt_snd
  have hD := continuousAt_pi.mp hd
  have hl (i j : Fin 6) := (cont_row i j).comp (hu.prodMk hd)
  have hr (i j : Fin 6) := (cont_row i j).comp (hv.prodMk hd)
  exact (((cont_minor (hD 0) (hD 1)).mul (cont_minor (hl 4 5) (hr 2 3))).sub
    ((cont_minor (hD 2) (hD 3)).mul (cont_minor (hl 4 5) (hr 0 1)))).sub
    ((cont_minor (hD 4) (hD 5)).mul (cont_minor (hl 0 1) (hr 2 3)))

theorem cont_quad {p : ClosedInput} : ContinuousAt quad p :=
  cont_mix continuousAt_fst.snd continuousAt_fst.snd

theorem cont_lin {p : ClosedInput} : ContinuousAt lin p :=
  (cont_mix continuousAt_fst.fst continuousAt_fst.snd).add
    (cont_mix continuousAt_fst.snd continuousAt_fst.fst)

theorem cont_const {p : ClosedInput} : ContinuousAt constTerm p :=
  cont_mix continuousAt_fst.fst continuousAt_fst.fst

theorem cont_disc {p : ClosedInput} : ContinuousAt disc p :=
  (cont_lin.pow 2).sub ((continuousAt_const.mul cont_quad).mul cont_const)

theorem cont_root {p : ClosedInput} (ha : quad p ≠ 0) : ContinuousAt root p :=
  (cont_lin.neg.sub cont_disc.sqrt).div (continuousAt_const.mul cont_quad)
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha)

theorem cont_lift {p : ClosedInput} (ha : quad p ≠ 0) : ContinuousAt liftInput p :=
  (continuousAt_fst.fst.add ((cont_root ha).smul continuousAt_fst.snd)).prodMk continuousAt_snd

/-- The same open-image argument works at any such simple real root. -/
theorem eventually_closed_of_ready {p : ClosedInput}
    (ha : quad p ≠ 0) (hd : 0 < disc p) (hr : 0 < root p) (hp : Ready (liftInput p)) :
    ∀ᶠ q in 𝓝 p, ClosedReachable q.1.1 q.1.2 q.2 := by
  filter_upwards [cont_quad.eventually_ne ha, cont_disc.eventually (Ioi_mem_nhds hd),
    (cont_root ha).eventually (Ioi_mem_nhds hr), (cont_lift ha).eventually (eventually_ready hp)]
    with q ha' hd' hr' hp'
  exact ⟨root q, hr', _, _, decompose_closed hp' (compatible ha' (le_of_lt hd'))⟩

theorem quad_ref : quad closedRef = -64 := by
  norm_num [quad, mix, row, minor, coeff, closedRef, v₀, D₁]

theorem lin_ref : lin closedRef = 0 := by
  norm_num [lin, mix, row, minor, coeff, closedRef, u₀, v₀, D₁]

theorem const_ref : constTerm closedRef = 64 := by
  norm_num [constTerm, mix, row, minor, coeff, closedRef, u₀, D₁]

theorem disc_ref : disc closedRef = 16384 := by
  rw [disc, discrim, quad_ref, lin_ref, const_ref]
  norm_num

theorem root_ref : root closedRef = 1 := by
  have hs : Real.sqrt 16384 = 128 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [root, quad_ref, lin_ref, disc_ref, hs]
  norm_num

theorem lift_ref : liftInput closedRef = p₁ := by
  rw [liftInput, root_ref, one_smul]
  refine Prod.ext ?_ rfl
  change u₀ + v₀ = a₀
  funext i
  fin_cases i <;> norm_num [u₀, v₀, a₀]

theorem pivot_ref : pivot p₁ = 384 := by
  norm_num [pivot, row, coeff, minor, p₁, D₁, a₀]

theorem last_ref : last p₁ = ![1, 4] := by
  funext i
  fin_cases i <;> norm_num [last, solve, row, rhs, coeff, minor, p₁, D₁, a₀]

theorem weights_ref : weights p₁ = W₁ := by
  funext i j
  simp only [weights, res, last_ref]
  fin_cases i <;> fin_cases j <;> norm_num [W₁, p₁, D₁, a₀]

theorem slopes_ref : slopes p₁ = ![1, 1, 1] := by
  funext i
  simp only [slopes, res, last_ref]
  fin_cases i <;> norm_num [p₁, D₁, a₀]

theorem tail_ref : minor (D₁ 4) (D₁ 5) = 16 := by
  norm_num [minor, D₁]

theorem ready_ref : Ready p₁ := by
  constructor
  · rw [pivot_ref]
    norm_num
  · intro i j hij
    rw [weights_ref]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;> norm_num [minor, W₁]
  · intro i
    rw [weights_ref]
    fin_cases i <;> norm_num [W₁]
  · intro i
    rw [slopes_ref]
    fin_cases i <;> norm_num
  · change 0 < minor (D₁ 4) (D₁ 5)
    rw [tail_ref]
    norm_num

end Closed

/-- An open image of unperturbed two-row frames, simultaneously for nearby
last two normalized rows of the external matrix. -/
theorem eventually_closed_reachable :
    ∀ᶠ p : ClosedInput in 𝓝 ((u₀, v₀), D₁), ClosedReachable p.1.1 p.1.2 p.2 := by
  apply Closed.eventually_closed_of_ready (p := closedRef)
  · rw [Closed.quad_ref]
    norm_num
  · rw [Closed.disc_ref]
    norm_num
  · rw [Closed.root_ref]
    norm_num
  · rw [Closed.lift_ref]
    exact Closed.ready_ref

/-- Eight free coordinates after quotienting the two-row frames. -/
theorem eventually_closed_graph :
    ∀ᶠ q : (Leaf × Leaf) × Graph in 𝓝 ((u₀, v₀), graphOf D₁),
      ClosedReachable q.1.1 q.1.2 (frameOf D₁ q.2) :=
  graph_eventually (P := fun p : ClosedInput => ClosedReachable p.1.1 p.1.2 p.2)
    (show minor (D₁ 4) (D₁ 5) ≠ 0 by rw [Closed.tail_ref]; norm_num) eventually_closed_reachable

end Boundary.Reach
