import Boundary.Bracket
import Boundary.Witness

/-! # Exact coordinate factors of the four wall brackets

For real parameters of either sign, determinant multilinearity gives
the selected opening variable times the bracket at opening one. A reverse
addition can change more than one row. Away from the external labels it
still acts on only one column, so the factorization follows term by term.
-/

noncomputable section

namespace Boundary

open Finset

-- Keep the elaborator away from the permutation expansion at size eight.
attribute [local irreducible] Matrix.det Positive

/-- The central pair and leaf `i` in increasing order. -/
def wallLabels (i : Fin 4) : Fin 4 → Fin 10 :=
  ![0, 1, ⟨2 * i.val + 2, by omega⟩, ⟨2 * i.val + 3, by omega⟩]

/-- The two initial leaves provide a common denominator. -/
def denominatorLabels : Fin 4 → Fin 10 := ![2, 3, 4, 5]

lemma wallLabels_pairs (i : Fin 4) : TwoPairs (wallLabels i) := by
  fin_cases i <;> unfold TwoPairs StrictMono <;> decide

lemma denominatorLabels_pairs : TwoPairs denominatorLabels := by
  unfold TwoPairs StrictMono
  decide

lemma wallLabels_disjoint (i : Fin 4) : ∀ j k, witnessCols i j ≠ wallLabels i k := by
  fin_cases i <;> decide

lemma denominatorLabels_disjoint : ∀ j k, denomCols j ≠ denominatorLabels k := by decide

/-- Vanishing when the designated opening is zero holds without any other
sign or smallness condition. -/
theorem bracket_openSource_zero (Z : Data) (a b x : Fin 4 → ℝ) {t : Fin 4 → ℝ}
    {i : Fin 4} (hi : t i = 0) :
    bracket (openSource a b x t * Z) Z (wallLabels i) = 0 := by
  apply bracket_eq_zero_of_support Z _ (wallLabels_pairs i) i
  intro j hj
  exact openSource_support a b x hi (hj 0) (hj 1)
    (fun he => hj 2 (Fin.ext he)) (fun he => hj 3 (Fin.ext he))

private def dst : Fin 4 → Fin 10 := ![4, 3, 8, 7]

/-- When opening `i` is changed, both affected columns belong either to
the four external labels or to the single receiving column `dst i`. -/
private lemma off_update (a b x t : Fin 4 → ℝ) (i u : Fin 4) (j : Fin 10) (r : ℝ)
    (hj : ∀ k, j ≠ wallLabels i k) (hd : j ≠ dst i) :
    openSource a b x t u j = openSource a b x (Function.update t i r) u j := by
  fin_cases i
  · have h3 : j ≠ 3 := hj 3
    have h4 : j ≠ 4 := hd
    simp [openSource, h3, h4]
  · have h3 : j ≠ 3 := hd
    have h4 : j ≠ 4 := hj 2
    simp [openSource, h3, h4]
  · have h7 : j ≠ 7 := hj 3
    have h8 : j ≠ 8 := hd
    simp [openSource, h7, h8]
  · have h7 : j ≠ 7 := hd
    have h8 : j ≠ 8 := hj 2
    simp [openSource, h7, h8]

private lemma off_zero (a b x t : Fin 4 → ℝ) (i : Fin 4) (j : Fin 10)
    (hj : ∀ k, j ≠ wallLabels i k) (hd : j ≠ dst i) :
    openSource a b x t i j = 0 := by
  rw [off_update a b x t i i j 0 hj hd]
  exact openSource_support a b x (Function.update_self i 0 t) (hj 0) (hj 1)
    (fun he => hj 2 (Fin.ext he)) (fun he => hj 3 (Fin.ext he))

private lemma at_destination (a b x t : Fin 4 → ℝ) (i : Fin 4) :
    openSource a b x t i (dst i) =
      t i * openSource a b x (Function.update t i 1) i (dst i) := by
  have hr (u : Fin 4 → ℝ) :
      openSource a b x u i (dst i) = u i * ![x 0, 1, x 2, 1] i := by
    rw [openSource_row]
    fin_cases i <;> norm_num [core, dst]
  rw [hr t, hr (Function.update t i 1), Function.update_self, one_mul]

/-- Each Laplace term along row `i` is zero or uses the receiving column.
In the second case its cofactor omits that column and so does not change. -/
private lemma minor_factor (a b x t : Fin 4 → ℝ) (i : Fin 4)
    {T : Fin 4 → Fin 10} (ht : StrictMono T) (hd : ∀ j k, T j ≠ wallLabels i k) :
    ((openSource a b x t).submatrix id T).det =
      t i * ((openSource a b x (Function.update t i 1)).submatrix id T).det := by
  let t' := Function.update t i 1
  rw [Matrix.det_succ_row _ i, Matrix.det_succ_row _ i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases hj : T j = dst i
  · have hc : ((openSource a b x t).submatrix id T).submatrix i.succAbove j.succAbove =
        ((openSource a b x t').submatrix id T).submatrix i.succAbove j.succAbove := by
      ext u v
      exact off_update a b x t i (i.succAbove u) (T (j.succAbove v)) 1 (hd _)
        (fun he => Fin.succAbove_ne j v (ht.injective (he.trans hj.symm)))
    rw [hc, hj, at_destination, mul_left_comm, mul_assoc]
  · rw [off_zero a b x t i (T j) (hd j) hj, off_zero a b x t' i (T j) (hd j) hj]
    simp only [mul_zero, zero_mul]

/-- Exact numerator factorization, with no positivity restrictions. -/
theorem bracket_openSource_factor (Z : Data) (a b x t : Fin 4 → ℝ) (i : Fin 4) :
    bracket (openSource a b x t * Z) Z (wallLabels i) =
      t i * bracket (openSource a b x (Function.update t i 1) * Z) Z (wallLabels i) := by
  rw [bracket_expansion, bracket_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rcases wallTerm_cases Z (wallLabels_pairs i) s hs with hz | ⟨T, ht, hd, he⟩
  · rw [hz, hz, mul_zero]
  rw [he, he, minor_factor a b x t i ht hd, mul_left_comm]

theorem bracket_openSource_denominator {Z : Data} (hZ : Positive Z)
    {a b x t : Fin 4 → ℝ} (h : StrictCore a b x) (ht : ∀ i, 0 ≤ t i) :
    0 < bracket (openSource a b x t * Z) Z denominatorLabels :=
  bracket_pos hZ (openSource_nonnegative h ht) denominatorLabels_pairs
    denomCols_strictMono denominatorLabels_disjoint (openSource_denom_pos h t)

theorem bracket_openSource_pos {Z : Data} (hZ : Positive Z)
    {a b x t : Fin 4 → ℝ} (h : StrictCore a b x) (ht : ∀ i, 0 ≤ t i)
    (i : Fin 4) (hi : 0 < t i) :
    0 < bracket (openSource a b x t * Z) Z (wallLabels i) :=
  bracket_pos hZ (openSource_nonnegative h ht) (wallLabels_pairs i)
    (witnessCols_strictMono i) (wallLabels_disjoint i) (openSource_witness_pos h i hi)

theorem bracket_openSource_coeff_pos {Z : Data} (hZ : Positive Z)
    {a b x t : Fin 4 → ℝ} (h : StrictCore a b x) (ht : ∀ i, 0 ≤ t i) (i : Fin 4) :
    0 < bracket (openSource a b x (Function.update t i 1) * Z) Z (wallLabels i) := by
  refine bracket_openSource_pos hZ (t := Function.update t i 1) h ?_ i (by simp)
  intro j
  by_cases he : j = i <;> simp [he, ht]

/-- Even containment in the row span of another nonnegative frame excludes
the negative side. The left multiplier need not be assumed invertible. -/
theorem opening_nonneg_of_source {Z : Data} (hZ : Positive Z)
    {a b x t : Fin 4 → ℝ}
    (hden : 0 < bracket (openSource a b x t * Z) Z denominatorLabels)
    (hcoeff : ∀ i, 0 < bracket (openSource a b x (Function.update t i 1) * Z)
      Z (wallLabels i))
    {C : Source} {U : Chart} (hC : Nonnegative C)
    (he : openSource a b x t * Z = U * (C * Z)) : ∀ i, 0 ≤ t i := by
  intro i
  have hprod := bracket_mul_nonneg hZ hC (wallLabels_pairs i) denominatorLabels_pairs U
  rw [← he] at hprod
  have hw := (mul_nonneg_iff_of_pos_right hden).mp hprod
  rw [bracket_openSource_factor Z a b x t i] at hw
  exact (mul_nonneg_iff_of_pos_right (hcoeff i)).mp hw

/-- In a domain with the five strict signs, the whole frame image is cut
out by the four nonnegative coordinates. This quantifies over *all*
possible source frames, not only the displayed open-source family. -/
theorem openSource_image_iff {Z : Data} (hZ : Positive Z)
    {a b x t : Fin 4 → ℝ} (h : StrictCore a b x)
    (hden : 0 < bracket (openSource a b x t * Z) Z denominatorLabels)
    (hcoeff : ∀ i, 0 < bracket (openSource a b x (Function.update t i 1) * Z)
      Z (wallLabels i)) :
    (∃ C : Source, SourceFrame C ∧ ∃ U : Chart, U.det ≠ 0 ∧
      openSource a b x t * Z = U * (C * Z)) ↔ ∀ i, 0 ≤ t i := by
  constructor
  · rintro ⟨C, hC, U, _, he⟩
    exact opening_nonneg_of_source hZ hden hcoeff hC.1 he
  · intro ht
    exact ⟨_, openSource_sourceFrame h ht, 1, by rw [Matrix.det_one]; exact one_ne_zero,
      (Matrix.one_mul _).symm⟩

section Continuity

open Topology Filter

variable {α : Type*} [TopologicalSpace α] {p : α}
    {Z : α → Data} {a b x t : α → Fin 4 → ℝ}

private lemma continuous_addColumn {C : α → Source} (hC : Continuous C)
    (s d : Fin 10) {r : α → ℝ} (hr : Continuous r) :
    Continuous (fun q => addColumn (C q) s d (r q)) :=
  hC.matrix_updateCol d ((continuous_pi fun i => hC.matrix_elem i d).add
    (hr.smul (continuous_pi fun i => hC.matrix_elem i s)))

lemma continuous_openSource (ha : Continuous a) (hb : Continuous b)
    (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun q => openSource (a q) (b q) (x q) (t q)) := by
  have hc : Continuous (fun q => core (a q) (b q)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [core, Matrix.of_apply, Matrix.cons_val] <;> fun_prop
  have hw (j : Fin 10) : Continuous fun q => leafWeight (x q) j := by
    fin_cases j <;> simp only [leafWeight, Matrix.cons_val] <;> fun_prop
  have hs : Continuous (fun q => sparse (a q) (b q) (x q)) :=
    continuous_matrix fun i j => (hc.matrix_elem i (slot j)).mul (hw j)
  have ct (i : Fin 4) := (continuous_apply i).comp ht
  exact continuous_addColumn (continuous_addColumn (continuous_addColumn
    (continuous_addColumn hs 3 4 (ct 0)) 4 3 (ct 1)) 7 8 (ct 2)) 8 7 (ct 3)

lemma continuous_bracket {Y : α → Frame} (hy : Continuous Y) (hz : Continuous Z)
    (I : Fin 4 → Fin 10) : Continuous fun q => bracket (Y q) (Z q) I := by
  have hs : Continuous (fun q => stack (Y q) ((Z q).submatrix I id)) := by
    apply continuous_matrix
    intro i j
    refine Fin.addCases (m := 4) (n := 4) (fun u => ?_) (fun u => ?_) i
    · simp only [stack_castAdd]
      exact hy.matrix_elem u j
    · simp only [stack_natAdd]
      exact hz.matrix_elem (I u) j
  exact hs.matrix_det

attribute [local irreducible] openSource bracket

lemma continuousAt_bracket_openSource (cZ : ContinuousAt Z p)
    (ca : ContinuousAt a p) (cb : ContinuousAt b p)
    (cx : ContinuousAt x p) (ct : ContinuousAt t p) (I : Fin 4 → Fin 10) :
    ContinuousAt (fun q => bracket (openSource (a q) (b q) (x q) (t q) * Z q) (Z q) I) p := by
  let block := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) × Data
  have hf : Continuous (fun v : block => bracket
      (openSource v.1 v.2.1 v.2.2.1 v.2.2.2.1 * v.2.2.2.2) v.2.2.2.2 I) := by
    apply continuous_bracket _ _ I
    · apply Continuous.matrix_mul
      · apply continuous_openSource <;> fun_prop
      · fun_prop
    · fun_prop
  exact ContinuousAt.comp' (x := p) (f := fun q => (a q, b q, x q, t q, Z q))
    (g := fun v : block => bracket
      (openSource v.1 v.2.1 v.2.2.1 v.2.2.2.1 * v.2.2.2.2) v.2.2.2.2 I)
    hf.continuousAt (ca.prodMk (cb.prodMk (cx.prodMk (ct.prodMk cZ))))

/-- A neighborhood in the unrestricted real parameters, including negative
openings, with all five strict inequalities needed to detect their signs. -/
theorem eventually_bracket_openSource
    (hZ : Positive (Z p)) (h : StrictCore (a p) (b p) (x p)) (ht : ∀ i, 0 ≤ t p i)
    (cZ : ContinuousAt Z p) (ca : ContinuousAt a p) (cb : ContinuousAt b p)
    (cx : ContinuousAt x p) (ct : ContinuousAt t p) :
    ∀ᶠ q in 𝓝 p,
      0 < bracket (openSource (a q) (b q) (x q) (t q) * Z q) (Z q) denominatorLabels ∧
      ∀ i, 0 < bracket (openSource (a q) (b q) (x q) (Function.update (t q) i 1) * Z q)
        (Z q) (wallLabels i) := by
  apply Eventually.and
  · exact (continuousAt_bracket_openSource cZ ca cb cx ct denominatorLabels).eventually
      (lt_mem_nhds (bracket_openSource_denominator hZ h ht))
  · refine eventually_all.mpr fun i => ?_
    have ct' : ContinuousAt (fun q => Function.update (t q) i 1) p :=
      ct.update i continuousAt_const
    exact (continuousAt_bracket_openSource cZ ca cb cx ct' (wallLabels i)).eventually
      (lt_mem_nhds (bracket_openSource_coeff_pos hZ h ht i))

/-- The positive image pulls back locally to exactly the closed orthant in
the four opening coordinates. The twelve core coordinates may also vary. -/
theorem eventually_openSource_image_iff {M : Data} (hM : Positive M)
    (h : StrictCore (a p) (b p) (x p)) (ht : ∀ i, 0 ≤ t p i)
    (ca : ContinuousAt a p) (cb : ContinuousAt b p)
    (cx : ContinuousAt x p) (ct : ContinuousAt t p) :
    ∀ᶠ q in 𝓝 p,
      (∃ C : Source, SourceFrame C ∧ ∃ U : Chart, U.det ≠ 0 ∧
        openSource (a q) (b q) (x q) (t q) * M = U * (C * M)) ↔ ∀ i, 0 ≤ t q i := by
  have hc := eventually_bracket_openSource (p := p) (Z := fun _ => M) (a := a) (b := b)
    (x := x) (t := t) hM h ht
    continuousAt_const ca cb cx ct
  have ha := continuousAt_pi.mp ca
  have hb := continuousAt_pi.mp cb
  have hx := continuousAt_pi.mp cx
  have ea : ∀ᶠ q in 𝓝 p, ∀ i, 0 < a q i :=
    eventually_all.mpr fun i => (ha i).eventually (lt_mem_nhds (h.ha i))
  have eb : ∀ᶠ q in 𝓝 p, ∀ i, 0 < b q i :=
    eventually_all.mpr fun i => (hb i).eventually (lt_mem_nhds (h.hb i))
  have ex : ∀ᶠ q in 𝓝 p, ∀ i, 0 < x q i :=
    eventually_all.mpr fun i => (hx i).eventually (lt_mem_nhds (h.hx i))
  have ec : ∀ᶠ q in 𝓝 p, ∀ i j, i < j →
      0 < b q i * a q j - a q i * b q j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hum := ((hb i).mul (ha j)).sub ((ha i).mul (hb j))
      exact (hum.eventually (lt_mem_nhds (h.hcross i j hij))).mono fun _ hr _ => hr
    · exact Eventually.of_forall fun _ he => (hij he).elim
  filter_upwards [hc, ea, eb, ex, ec] with q hq hqa hqb hqx hqc
  exact openSource_image_iff hM (a := a q) (b := b q) (x := x q) (t := t q)
    ⟨hqa, hqb, hqx, hqc⟩ hq.1 hq.2

end Continuity

end Boundary
