import Boundary.RankDrop
import Boundary.Leaf
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Common transversals on the real quotient chart

The columns of `D` are the coordinates of two spanning rows in the six-dimensional
space with basis the projected rows 3 through 8. The last two columns are pivots.
A vector `v` of that space maps to its first four coordinates after the two
pivots have been eliminated. The resulting two coordinate blocks correspond to
the first and second leaves. All graph matrices below act on column vectors.
-/

noncomputable section

namespace Boundary.Transversal

open Matrix
open Boundary.Reach (Columns Leaf minor D₀)

/-- The normalized frame with the same row space as `D` when the pivot is nonzero. -/
def normalize (D : Columns) : Columns :=
  fun i => ![minor (D i) (D 5) / minor (D 4) (D 5),
             minor (D 4) (D i) / minor (D 4) (D 5)]

def Normalized (E : Columns) : Prop := E 4 = ![1, 0] ∧ E 5 = ![0, 1]

theorem normalized {D : Columns} (h : minor (D 4) (D 5) ≠ 0) : Normalized (normalize D) := by
  have eq (v : Reach.Vec) : minor v v = 0 := by unfold minor; ring
  simp [Normalized, normalize, eq, div_self h]

/-- Projection along an already normalized two-row frame. -/
def project (E : Columns) (v : Leaf) : V := fun i =>
  v i.castSucc.castSucc - E i.castSucc.castSucc 0 * v 4 - E i.castSucc.castSucc 1 * v 5

theorem project_add (E : Columns) (u v : Leaf) :
    project E (u + v) = project E u + project E v := by
  funext i
  simp only [project, Pi.add_apply]
  ring

theorem project_smul (E : Columns) (c : ℝ) (v : Leaf) :
    project E (c • v) = c • project E v := by
  funext i
  simp only [project, Pi.smul_apply, smul_eq_mul]
  ring

/-- The kernel is exactly the two-row subspace, including when the
first four entries of either spanning row all vanish. -/
theorem project_eq_zero_iff {E : Columns} (he : Normalized E) (v : Leaf) :
    project E v = 0 ↔ ∃ r s : ℝ, ∀ i, v i = E i 0 * r + E i 1 * s := by
  constructor
  · intro h
    refine ⟨v 4, v 5, ?_⟩
    have eq (i : Fin 4) :
        v i.castSucc.castSucc = E i.castSucc.castSucc 0 * v 4 + E i.castSucc.castSucc 1 * v 5 := by
      have hi := congrFun h i
      simp only [project, Pi.zero_apply] at hi
      linear_combination hi
    intro i
    fin_cases i
    · exact eq 0
    · exact eq 1
    · exact eq 2
    · exact eq 3
    · simp [he.1]
    · simp [he.2]
  · rintro ⟨r, s, h⟩
    funext i
    simp [project, h i.castSucc.castSucc, h 4, h 5, he.1, he.2]

/-- Coordinates of two generators in the first block. -/
def left (x y : V) : Block := !![x 0, y 0; x 1, y 1]

/-- Coordinates of the same two generators in the second block. -/
def right (x y : V) : Block := !![x 2, y 2; x 3, y 3]

def graph (x y : V) : Block := right x y * (left x y)⁻¹

/-- An expression with the unique denominator displayed, for clearing
denominators in the rank equations. -/
theorem graph_fraction (x y : V) :
    graph x y = (left x y).det⁻¹ • (right x y * (left x y).adjugate) := by
  rw [graph, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]

theorem graph_times_left {x y : V} (h : (left x y).det ≠ 0) :
    graph x y * left x y = right x y := by
  rw [graph, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.mul_one]

/-- The graph computed from two generators contains both of them. -/
theorem graph_contains {x y : V} (h : (left x y).det ≠ 0) :
    residual (graph x y) x = 0 ∧ residual (graph x y) y = 0 := by
  have hxy (i j : Fin 2) := congrFun (congrArg (fun M : Block => M i) (graph_times_left h)) j
  have h00 := hxy 0 0
  have h01 := hxy 0 1
  have h10 := hxy 1 0
  have h11 := hxy 1 1
  simp [Matrix.mul_apply, left, right, Fin.sum_univ_two] at h00 h01 h10 h11
  constructor <;> funext i <;> fin_cases i <;>
    simp [residual, fstImage, sndImage, h00, h01, h10, h11]

/-- The two generators of the third leaf, in the fixed six-dimensional basis. -/
def e₄ : Leaf := ![0, 0, 0, 0, 1, 0]
def e₅ : Leaf := ![0, 0, 0, 0, 0, 1]

def third (E : Columns) : Block := graph (project E e₄) (project E e₅)

def fourth (E : Columns) (u v : Leaf) : Block := graph (project E u) (project E v)

/-- Transposed blocks of the first four columns of the normalized row frame. -/
def early (E : Columns) : Block := !![E 0 0, E 0 1; E 1 0, E 1 1]
def late (E : Columns) : Block := !![E 2 0, E 2 1; E 3 0, E 3 1]

theorem third_formula (E : Columns) : third E = late E * (early E)⁻¹ := by
  have hl : left (project E e₄) (project E e₅) = -early E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [left, early, project, e₄, e₅]
  have hr : right (project E e₄) (project E e₅) = -late E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [right, late, project, e₄, e₅]
  have hn : (-early E)⁻¹ = -(early E)⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.inv_def, adjugate_fin_two, det_neg]
  rw [third, graph, hl, hr, hn, neg_mul_neg]

/-- Fourth-leaf generators at the reference point. -/
def ninth : Leaf := ![-7, 6, -5, 4, -3, 2]
def tenth : Leaf := ![-6, 5, -4, 3, -2, 1]

theorem reference_normalize :
    normalize D₀ = ![![76/17, 26/17], ![28/17, 74/17], ![2, 0], ![2/17, 32/17],
      ![1, 0], ![0, 1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [normalize, D₀, minor]

theorem reference_third :
    (left (project (normalize D₀) e₄) (project (normalize D₀) e₅)).det = 288 / 17 ∧
    third (normalize D₀) = graphThree := by
  rw [reference_normalize]
  constructor
  · norm_num [left, project, e₄, e₅, det_fin_two]
  · rw [third_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [graphThree, early, late, Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two,
        det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem reference_fourth :
    (left (project (normalize D₀) ninth) (project (normalize D₀) tenth)).det = 171 / 17 ∧
    fourth (normalize D₀) ninth tenth = graphFour := by
  have h₉ : project (normalize D₀) ninth = ![57/17, 38/17, 1, 10/17] := by
    rw [reference_normalize]
    funext i
    fin_cases i <;> norm_num [project, ninth]
  have h₁₀ : project (normalize D₀) tenth = ![24/17, 67/17, 0, 23/17] := by
    rw [reference_normalize]
    funext i
    fin_cases i <;> norm_num [project, tenth]
  rw [fourth, h₉, h₁₀]
  constructor
  · norm_num [left, det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [graphFour, graph, left, right, Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two,
        det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

open Filter Topology

/-- Open graph chart conditions. There is no assertion here that an arbitrary
point of the chart is in a recursive region. -/
structure Valid (E : Columns) (u v : Leaf) : Prop where
  h3 : (left (project E e₄) (project E e₅)).det ≠ 0
  h4 : (left (project E u) (project E v)).det ≠ 0
  hdisc : disc (third E) (fourth E u v) < 0

theorem reference_valid : Valid (normalize D₀) ninth tenth := by
  constructor
  · rw [reference_third.1]
    norm_num
  · rw [reference_fourth.1]
    norm_num
  · rw [reference_third.2, reference_fourth.2]
    exact graph_certificate.2.2.2

theorem Valid.rigid {E : Columns} {u v : Leaf} (h : Valid E u v) {x : V}
    (hm : MinorsVanish (system (third E) (fourth E u v) x)) : x = 0 :=
  eq_zero_of_minors h.hdisc hm

theorem Valid.in_rows {E : Columns} {u v w : Leaf} (h : Valid E u v) (he : Normalized E)
    (hm : MinorsVanish (system (third E) (fourth E u v) (project E w))) :
    ∃ r s : ℝ, ∀ i, w i = E i 0 * r + E i 1 * s :=
  (project_eq_zero_iff he _).mp (h.rigid hm)

theorem continuousAt_normalize {D : Columns} (hd : minor (D 4) (D 5) ≠ 0) :
    ContinuousAt normalize D := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hc (a b : Fin 6) : ContinuousAt (fun F : Columns => minor (F a) (F b)) D := by
    unfold minor
    fun_prop
  fin_cases j
  · exact (hc i 5).div (hc 4 5) hd
  · exact (hc 4 i).div (hc 4 5) hd

section Continuity

variable {X : Type*} [TopologicalSpace X] {x y : X → V} {p : X}

private theorem continuous_left (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => left (x t) (y t) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [left] <;> fun_prop

private theorem continuous_right (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => right (x t) (y t) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [right] <;> fun_prop

private theorem continuousAt_graph (hx : Continuous x) (hy : Continuous y)
    (hd : (left (x p) (y p)).det ≠ 0) : ContinuousAt (fun t => graph (x t) (y t)) p := by
  have hi : ContinuousAt Inv.inv (left (x p) (y p)) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact (continuous_right hx hy).continuousAt.mul
    (ContinuousAt.comp' (x := p) (f := fun t => left (x t) (y t)) (g := Inv.inv)
      hi (continuous_left hx hy).continuousAt)

/-- Any continuous family of normalized row frames and external vectors can be
substituted before taking the open locus. -/
theorem isOpen_valid {E : X → Columns} {u v : X → Leaf}
    (he : Continuous E) (hu : Continuous u) (hv : Continuous v) :
    IsOpen {p | Valid (E p) (u p) (v p)} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  change Valid (E t) (u t) (v t) at ht
  change ∀ᶠ r in 𝓝 t, Valid (E r) (u r) (v r)
  have hc (w : X → Leaf) (hw : Continuous w) : Continuous (fun r => project (E r) (w r)) := by
    apply continuous_pi
    intro i
    unfold project
    fun_prop
  have h4 := hc (fun _ => e₄) continuous_const
  have h5 := hc (fun _ => e₅) continuous_const
  have hU := hc u hu
  have hV := hc v hv
  have h3' := (continuousAt_graph (p := t) h4 h5 ht.h3).prodMk
    (continuousAt_graph (p := t) hU hV ht.h4)
  have hn : ∀ᶠ q in 𝓝 (third (E t), fourth (E t) (u t) (v t)), disc q.1 q.2 < 0 :=
    (isOpen_negative (X := Block × Block) continuous_fst continuous_snd).mem_nhds ht.hdisc
  filter_upwards [((continuous_left h4 h5).matrix_det.continuousAt.eventually_ne ht.h3),
    ((continuous_left hU hV).matrix_det.continuousAt.eventually_ne ht.h4),
    h3'.eventually hn] with r hr₃ hr₄ hr
  exact ⟨hr₃, hr₄, hr⟩

/-- Version at one point, allowing rational parameterizations. -/
theorem Valid.eventually {E : X → Columns} {u v : X → Leaf} (h : Valid (E p) (u p) (v p))
    (he : ContinuousAt E p) (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ∀ᶠ t in 𝓝 p, Valid (E t) (u t) (v t) := by
  have ho := isOpen_valid (X := Columns × Leaf × Leaf) continuous_fst
    continuous_snd.fst continuous_snd.snd
  have hn : ∀ᶠ q in 𝓝 (E p, u p, v p), Valid q.1 q.2.1 q.2.2 := ho.mem_nhds h
  exact (he.prodMk (hu.prodMk hv)).eventually hn

end Continuity

/-- A full Euclidean neighborhood in the two-row frame and both independent
external leaf generators, before quotienting by a change of frame. -/
theorem reference_neighborhood :
    ∀ᶠ p in 𝓝 (D₀, ninth, tenth), minor (p.1 4) (p.1 5) ≠ 0 ∧
      Valid (normalize p.1) p.2.1 p.2.2 := by
  have hd : minor (D₀ 4) (D₀ 5) ≠ 0 := by norm_num [D₀, minor]
  have hc : Continuous (fun p : Columns × Leaf × Leaf => minor (p.1 4) (p.1 5)) := by
    unfold minor
    fun_prop
  exact (hc.continuousAt.eventually_ne hd).and
    (Valid.eventually (p := (D₀, ninth, tenth)) (E := fun p : Columns × Leaf × Leaf => normalize p.1)
      (u := fun p => p.2.1) (v := fun p => p.2.2) reference_valid
      (ContinuousAt.comp' (x := (D₀, ninth, tenth)) (f := fun p : Columns × Leaf × Leaf => p.1)
        (g := normalize) (continuousAt_normalize hd) continuous_fst.continuousAt)
      continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt)

end Boundary.Transversal
