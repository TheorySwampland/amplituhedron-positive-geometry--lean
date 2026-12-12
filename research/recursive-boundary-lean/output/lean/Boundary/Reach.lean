import Boundary.LeafInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A jointly open set of attained two-row frames

All six external coefficients and all twelve frame entries are allowed to
vary. No tangent-space computation or inverse function theorem is needed.
-/

noncomputable section

namespace Boundary.Reach

open Filter Topology

theorem cont_minor {X : Type*} [TopologicalSpace X] {y : X} {u v : X → Vec}
    (hu : ContinuousAt u y) (hv : ContinuousAt v y) :
    ContinuousAt (fun p => minor (u p) (v p)) y :=
  ((continuousAt_pi.mp hu 0).mul (continuousAt_pi.mp hv 1)).sub
    ((continuousAt_pi.mp hu 1).mul (continuousAt_pi.mp hv 0))

private theorem cont_a {p : Input} (i : Fin 6) : ContinuousAt (fun q : Input => q.1 i) p :=
  continuousAt_pi.mp continuous_fst.continuousAt i

theorem cont_D {p : Input} (i : Fin 6) : ContinuousAt (fun q : Input => q.2 i) p :=
  continuousAt_pi.mp continuous_snd.continuousAt i

theorem cont_row {p : Input} (i j : Fin 6) : ContinuousAt (row i j) p :=
  ((cont_a j).smul (cont_D i)).sub ((cont_a i).smul (cont_D j))

theorem cont_rhs {p : Input} (i j : Fin 6) : ContinuousAt (rhs i j) p :=
  cont_minor (cont_D i) (cont_D j)

theorem cont_pivot {p : Input} : ContinuousAt pivot p :=
  cont_minor (cont_row 0 1) (cont_row 2 3)

theorem cont_last {p : Input} (hp : pivot p ≠ 0) : ContinuousAt last p := by
  apply continuousAt_pi.mpr
  intro j
  exact (((cont_rhs 0 1).mul (continuousAt_pi.mp (cont_row 2 3) j)).sub
    ((cont_rhs 2 3).mul (continuousAt_pi.mp (cont_row 0 1) j))).div cont_pivot hp

theorem cont_res {p : Input} (hp : pivot p ≠ 0) (i : Fin 6) : ContinuousAt (res i) p :=
  (cont_D i).sub ((cont_a i).smul (cont_last hp))

theorem cont_weights {p : Input} (hp : pivot p ≠ 0) : ContinuousAt weights p := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact cont_res hp 0
  · exact cont_res hp 2
  · exact cont_res hp 4
  · exact cont_last hp

theorem cont_gap {p : Input} (hp : pivot p ≠ 0) : ContinuousAt gap p :=
  cont_minor (cont_res hp 4) (cont_last hp)

theorem cont_ratios {p : Input} (h : Good p) : ContinuousAt ratios p := by
  have hp := h.hpivot.ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (continuousAt_pi.mp (cont_res hp 1) 0).div
      (continuousAt_pi.mp (cont_res hp 0) 0) (h.hfirst 0).ne'
  · exact (continuousAt_pi.mp (cont_res hp 3) 0).div
      (continuousAt_pi.mp (cont_res hp 2) 0) (h.hfirst 1).ne'
  · exact (cont_minor (cont_D 5) (cont_last hp)).div
      (cont_gap hp) (h.hW 2 3 (by decide)).ne'

theorem cont_opening {p : Input} (h : Good p) : ContinuousAt opening p :=
  ((cont_minor (cont_res h.hpivot.ne' 4) (cont_D 5)).div
    (cont_gap h.hpivot.ne') (h.hW 2 3 (by decide)).ne').sub (cont_a 5)

theorem pos_near {p : Input} {f : Input → ℝ} (hc : ContinuousAt f p)
    (hp : 0 < f p) : ∀ᶠ q in 𝓝 p, 0 < f q :=
  hc.eventually (Ioi_mem_nhds hp)

/-- The section persists on a joint neighborhood of *any* good point. -/
theorem eventually_good {p : Input} (h : Good p) : ∀ᶠ q in 𝓝 p, Good q := by
  have hw := continuousAt_pi.mp (cont_weights h.hpivot.ne')
  have hm : ∀ᶠ q in 𝓝 p, ∀ i j, i < j → 0 < minor (weights q i) (weights q j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact (pos_near (cont_minor (hw i) (hw j)) (h.hW i j hij)).mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  have hfirst : ∀ᶠ q in 𝓝 p, ∀ i, 0 < weights q i 0 :=
    eventually_all.mpr fun i => pos_near (continuousAt_pi.mp (hw i) 0) (h.hfirst i)
  have hx : ∀ᶠ q in 𝓝 p, ∀ i, 0 < ratios q i :=
    eventually_all.mpr fun i => pos_near (continuousAt_pi.mp (cont_ratios h) i) (h.hx i)
  filter_upwards [pos_near cont_pivot h.hpivot, hm, hfirst, hx, pos_near (cont_opening h) h.ht,
    pos_near (cont_minor (cont_D 4) (cont_D 5)) h.htail] with q hδ hm' hw' hx' ht hd
  exact ⟨hδ, hm', hw', hx', ht, hd⟩

def W₀ : Fin 4 → Vec := ![![4, 6], ![2, 7], ![2, 11], ![2, 15]]

theorem pivot_ref : pivot p₀ = 6144 := by
  norm_num [pivot, row, coeff, minor, p₀, D₀, a₀]

theorem last_ref : last p₀ = ![2, 15] := by
  funext i
  fin_cases i <;> norm_num [last, solve, row, rhs, coeff, minor, p₀, D₀, a₀]

theorem weights_ref : weights p₀ = W₀ := by
  funext i j
  simp only [weights, res, last_ref]
  fin_cases i <;> fin_cases j <;> norm_num [W₀, p₀, D₀, a₀]

theorem gap_ref : gap p₀ = 8 := by
  norm_num only [gap, res, last_ref]
  norm_num [minor, p₀, D₀, a₀]

theorem ratios_ref : ratios p₀ = ![1, 1, 1] := by
  funext i
  simp only [ratios, res, gap_ref, last_ref]
  fin_cases i <;> norm_num [minor, p₀, D₀, a₀]

theorem opening_ref : opening p₀ = 1 / 2 := by
  simp only [opening, res, gap_ref, last_ref]
  norm_num [minor, p₀, D₀, a₀]

theorem tail_ref : minor (D₀ 4) (D₀ 5) = 68 := by
  norm_num [minor, D₀]

theorem good_ref : Good p₀ := by
  constructor
  · rw [pivot_ref]
    norm_num
  · intro i j hij
    rw [weights_ref]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;> norm_num [minor, W₀]
  · intro i
    rw [weights_ref]
    fin_cases i <;> norm_num [W₀]
  · intro i
    rw [ratios_ref]
    fin_cases i <;> norm_num
  · rw [opening_ref]
    norm_num
  · change 0 < minor (D₀ 4) (D₀ 5)
    rw [tail_ref]
    norm_num

/-- Explicit reference point with positive fourth opening. -/
theorem decompose_ref : Decomposition a₀ D₀ W₀ ![1, 1, 1] (1 / 2) := by
  rw [← weights_ref, ← ratios_ref, ← opening_ref]
  exact decompose good_ref

/-- All frames in a joint open neighborhood have a strictly positive lift. -/
theorem eventually_reachable : ∀ᶠ p : Input in 𝓝 (a₀, D₀), Reachable p.1 p.2 :=
  (eventually_good good_ref).mono fun _ h => reachable_of_good h


/-- Eight free coordinates on the chart where the last two columns form a basis. -/
abbrev Graph := Fin 4 → Vec

def graphOf (D : Columns) : Graph := fun i =>
  ![minor (D i.castSucc.castSucc) (D 5) / minor (D 4) (D 5),
    minor (D 4) (D i.castSucc.castSucc) / minor (D 4) (D 5)]

def liftCol (D : Columns) (u : Vec) : Vec := u 0 • D 4 + u 1 • D 5

/-- A continuous representative of a varying plane with the two pivots fixed. -/
def frameOf (D : Columns) (g : Graph) : Columns :=
  ![liftCol D (g 0), liftCol D (g 1), liftCol D (g 2), liftCol D (g 3), D 4, D 5]

theorem frameOf_graphOf {D : Columns} (h : minor (D 4) (D 5) ≠ 0) :
    frameOf D (graphOf D) = D := by
  funext i
  fin_cases i
  · exact (basis_eq h (D 0)).symm
  · exact (basis_eq h (D 1)).symm
  · exact (basis_eq h (D 2)).symm
  · exact (basis_eq h (D 3)).symm
  · rfl
  · rfl

theorem graphOf_frameOf {D : Columns} (h : minor (D 4) (D 5) ≠ 0) (g : Graph) :
    graphOf (frameOf D g) = g := by
  funext i
  have he : frameOf D g i.castSucc.castSucc = liftCol D (g i) := by fin_cases i <;> rfl
  unfold graphOf
  rw [he]
  change ![minor (liftCol D (g i)) (D 5) / minor (D 4) (D 5),
    minor (D 4) (liftCol D (g i)) / minor (D 4) (D 5)] = g i
  apply funext
  rw [Fin.forall_fin_two]
  constructor
  · change minor (liftCol D (g i)) (D 5) / minor (D 4) (D 5) = g i 0
    rw [div_eq_iff h]
    simp only [minor, liftCol, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  · change minor (D 4) (liftCol D (g i)) / minor (D 4) (D 5) = g i 1
    rw [div_eq_iff h]
    simp only [minor, liftCol, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

theorem continuous_frameOf (D : Columns) : Continuous (frameOf D) := by
  have hl : Continuous (liftCol D) :=
    ((continuous_apply 0).smul continuous_const).add ((continuous_apply 1).smul continuous_const)
  apply continuous_pi
  intro i
  fin_cases i
  · exact hl.comp (continuous_apply 0)
  · exact hl.comp (continuous_apply 1)
  · exact hl.comp (continuous_apply 2)
  · exact hl.comp (continuous_apply 3)
  · exact continuous_const
  · exact continuous_const

theorem graph_eventually {X : Type*} [TopologicalSpace X] {x : X} {D : Columns}
    (h : minor (D 4) (D 5) ≠ 0) {P : X × Columns → Prop} (hp : ∀ᶠ p in 𝓝 (x, D), P p) :
    ∀ᶠ q : X × Graph in 𝓝 (x, graphOf D), P (q.1, frameOf D q.2) := by
  let F : X × Graph → X × Columns := fun q => (q.1, frameOf D q.2)
  have hc : Continuous F := continuous_fst.prodMk ((continuous_frameOf D).comp continuous_snd)
  have ht := hc.tendsto (x, graphOf D)
  rw [show F (x, graphOf D) = (x, D) by simp [F, frameOf_graphOf h]] at ht
  exact ht.eventually hp

def graph₀ : Graph := graphOf D₀

theorem graph_ref :
    graph₀ = ![![76 / 17, 26 / 17], ![28 / 17, 74 / 17], ![2, 0], ![2 / 17, 32 / 17]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [graph₀, graphOf, minor, D₀, Fin.castSucc]

/-- Joint openness in external coefficients and the eight plane coordinates. -/
theorem eventually_graph :
    ∀ᶠ q : Leaf × Graph in 𝓝 (a₀, graph₀), Reachable q.1 (frameOf D₀ q.2) :=
  graph_eventually (P := fun p : Input => Reachable p.1 p.2)
    (show minor (D₀ 4) (D₀ 5) ≠ 0 by rw [tail_ref]; norm_num) eventually_reachable

end Boundary.Reach
