import Boundary.Witness
import Boundary.Leaf
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A positive-core degeneration in actual frame coordinates

Take any positive two-row frame on the leaves. Two three-column circuits
give kernel vectors with one zero each. Positive combinations supply the
central columns of the strict chart. Letting their common scale tend to
infinity and changing the four-row frame by positive determinant gives an
explicit affine path with a finite endpoint. The fourth leaf ratio and the
fourth opening remain fixed throughout, including the case of a zero opening.
-/

noncomputable section

namespace Boundary.Reach

open Filter Topology

attribute [local irreducible] Matrix.det

/-- Positivity of all ordered minors of the two-row leaf frame. -/
def PositiveWeights (W : Fin 4 → Vec) : Prop :=
  ∀ i j, i < j → 0 < minor (W i) (W j)

/-- Kernel coefficients from the circuits on the first and last three columns.
The two vectors used below are the sums with coefficients (1,1) and (2,1). -/
def circuit (W : Fin 4 → Vec) (c : ℝ) : Fin 4 → ℝ :=
  ![c * minor (W 1) (W 2),
    c * minor (W 0) (W 2) + minor (W 2) (W 3),
    c * minor (W 0) (W 1) + minor (W 1) (W 3),
    minor (W 1) (W 2)]

variable {W : Fin 4 → Vec} {x : Fin 4 → ℝ} {ε : ℝ}

theorem PositiveWeights.circuit_pos (hW : PositiveWeights W) {c : ℝ} (hc : 0 < c) :
    ∀ i, 0 < circuit W c i := by
  intro i
  fin_cases i
  · exact mul_pos hc (hW 1 2 (by decide))
  · exact add_pos (mul_pos hc (hW 0 2 (by decide))) (hW 2 3 (by decide))
  · exact add_pos (mul_pos hc (hW 0 1 (by decide))) (hW 1 3 (by decide))
  · exact hW 1 2 (by decide)

set_option maxHeartbeats 600000 in
/-- The only non-monomial case (indices 1 and 2) is the two-row Plücker identity. -/
theorem PositiveWeights.cross (hW : PositiveWeights W) (i j : Fin 4) (hij : i < j) :
    0 < circuit W 2 i * circuit W 1 j - circuit W 1 i * circuit W 2 j := by
  have hm (k l : Fin 4) (h : k < l) := mul_pos (hW 1 2 (by decide)) (hW k l h)
  fin_cases i <;> fin_cases j <;> try exact (absurd hij (by decide))
  · convert hm 2 3 (by decide) using 1 <;> norm_num [circuit] <;> ring
  · convert hm 1 3 (by decide) using 1 <;> norm_num [circuit] <;> ring
  · convert hm 1 2 (by decide) using 1 <;> norm_num [circuit] <;> ring
  · convert hm 0 3 (by decide) using 1 <;> norm_num [circuit, minor] <;> ring
  · convert hm 0 2 (by decide) using 1 <;> norm_num [circuit] <;> ring
  · convert hm 0 1 (by decide) using 1 <;> norm_num [circuit] <;> ring

def scaledCircuit (W : Fin 4 → Vec) (c ε : ℝ) : Fin 4 → ℝ :=
  fun i => circuit W c i / ε

theorem PositiveWeights.strictCore (hW : PositiveWeights W)
    (hx : ∀ i, 0 < x i) (he : 0 < ε) :
    StrictCore (scaledCircuit W 1 ε) (scaledCircuit W 2 ε) x := by
  refine ⟨fun i => div_pos (hW.circuit_pos zero_lt_one i) he,
    fun i => div_pos (hW.circuit_pos (by norm_num : (0 : ℝ) < 2) i) he, hx, ?_⟩
  intro i j hij
  unfold scaledCircuit
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
  exact div_pos (hW.cross i j hij) (mul_pos he he)

/-- The positive, invertible row operation for `ε > 0`. At zero only the
two rows of weights remain. -/
def rowScale (W : Fin 4 → Vec) (ε : ℝ) : Chart :=
  !![ε, 0, 0, 0;
     0, ε, 0, 0;
     W 0 0, W 1 0, W 2 0, W 3 0;
     W 0 1, W 1 1, W 2 1, W 3 1]

theorem PositiveWeights.det_rowScale (hW : PositiveWeights W) (he : 0 < ε) :
    0 < (rowScale W ε).det := by
  have h : (rowScale W ε).det = ε * ε * minor (W 2) (W 3) := by
    rw [sourceDet4]
    norm_num [sourceLap, rowScale, minor] <;> ring
  rw [h]
  exact mul_pos (mul_pos he he) (hW 2 3 (by decide))

/-- The source path has no denominator and so extends through zero. -/
def sourcePath (W : Fin 4 → Vec) (x : Fin 4 → ℝ) (t ε : ℝ) : Source :=
  !![circuit W 1 0, circuit W 2 0, ε, ε * x 0, 0, 0, 0, 0, 0, 0;
    -circuit W 1 1, -circuit W 2 1, 0, 0, ε, ε * x 1, 0, 0, 0, 0;
     0, 0, W 0 0, W 0 0 * x 0, W 1 0, W 1 0 * x 1, W 2 0,
       W 2 0 * x 2 + W 3 0 * t, W 3 0, W 3 0 * x 3;
     0, 0, W 0 1, W 0 1 * x 0, W 1 1, W 1 1 * x 1, W 2 1,
       W 2 1 * x 2 + W 3 1 * t, W 3 1, W 3 1 * x 3]

set_option maxHeartbeats 600000 in
theorem continuous_sourcePath (W : Fin 4 → Vec) (x : Fin 4 → ℝ) (t : ℝ) :
    Continuous (sourcePath W x t) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sourcePath] <;> first
    | exact continuous_const
    | exact continuous_id
    | exact continuous_id.mul continuous_const

set_option maxHeartbeats 1800000 in
/-- Cancellation is exact in the last two rows, so there is no limit of
indeterminate sign hidden in the choice of the frame. -/
theorem sourcePath_eq (W : Fin 4 → Vec) (x : Fin 4 → ℝ) (t : ℝ) (he : ε ≠ 0) :
    sourcePath W x t ε = rowScale W ε *
      openSource (scaledCircuit W 1 ε) (scaledCircuit W 2 ε) x ![0, 0, 0, t] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [openSource_row]
  fin_cases i <;> fin_cases j <;>
    norm_num [sourcePath, rowScale, core, scaledCircuit]
  all_goals
    first
    | ring1
    | (field_simp <;> norm_num [circuit, minor] <;> ring)

/-- The normalized limiting four-frame with the central directions explicit. -/
def centerFrame (D : Columns) : Frame :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, D 0 0, D 1 0, D 2 0, D 3 0, D 4 0, D 5 0;
     0, 0, D 0 1, D 1 1, D 2 1, D 3 1, D 4 1, D 5 1]

/-- `M` is expressed in its leading eight rows as basis. -/
def LeadingBasis (M : Data) : Prop :=
  M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1

def tailSum (M : Data) (r : ℝ) : Leaf :=
  fun j => M 8 j.succ.succ + r * M 9 j.succ.succ

/-- Project the four leaf vectors, then take linear combinations with rows of `W`. -/
def projected (W : Fin 4 → Vec) (x : Fin 4 → ℝ) (t : ℝ) (u : Leaf) : Columns :=
  ![W 0 + u 0 • W 3, x 0 • W 0 + u 1 • W 3,
    W 1 + u 2 • W 3, x 1 • W 1 + u 3 • W 3,
    W 2 + u 4 • W 3, x 2 • W 2 + (u 5 + t) • W 3]

variable {M : Data}

theorem LeadingBasis.mul_apply (hM : LeadingBasis M) (C : Source) (i : Fin 4) (j : Fin 8) :
    (C * M) i j = C i j.castSucc.castSucc + C i 8 * M 8 j + C i 9 * M 9 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  change ((C.submatrix id (fun k : Fin 8 => k.castSucc.castSucc)) *
      M.submatrix (fun k : Fin 8 => k.castSucc.castSucc) id) i j +
      C i 8 * M 8 j + C i 9 * M 9 j = _
  unfold LeadingBasis at hM
  rw [hM, Matrix.mul_one] <;> rfl

/-- Lower left entries depend on the choice of representatives of the two
quotient rows. They do not affect the determinant. -/
def basisFactor (W : Fin 4 → Vec) (Y : Frame) : Chart :=
  !![circuit W 1 0, circuit W 2 0, 0, 0;
    -circuit W 1 1, -circuit W 2 1, 0, 0;
     Y 2 0, Y 2 1, 1, 0;
     Y 3 0, Y 3 1, 0, 1]

theorem PositiveWeights.det_basisFactor (hW : PositiveWeights W) (Y : Frame) :
    0 < (basisFactor W Y).det := by
  have h : (basisFactor W Y).det =
      circuit W 2 0 * circuit W 1 1 - circuit W 1 0 * circuit W 2 1 := by
    rw [sourceDet4]
    norm_num [sourceLap, basisFactor] <;> ring
  rw [h]
  exact hW.cross 0 1 (by decide)

set_option maxHeartbeats 1800000 in
theorem LeadingBasis.endpoint (hM : LeadingBasis M) (W : Fin 4 → Vec)
    (x : Fin 4 → ℝ) (t : ℝ) :
    sourcePath W x t 0 * M =
      basisFactor W (sourcePath W x t 0 * M) * centerFrame (projected W x t (tailSum M (x 3))) := by
  ext i j
  conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [basisFactor, centerFrame]
  all_goals
    rw [hM.mul_apply]
    norm_num [sourcePath, projected, tailSum, Matrix.cons_val, Fin.castSucc, Fin.succ]
    <;> ring


/-- Fixed strict leaf ratios and fourth opening, with arbitrary strict central
parameters and arbitrary orientation-preserving change of frame. -/
def strictLift (M : Data) (x : Fin 4 → ℝ) (t : ℝ) : Set Frame :=
  {Y | ∃ (a b : Fin 4 → ℝ) (L : Chart), StrictCore a b x ∧ 0 < L.det ∧
    Y = L * (openSource a b x ![0, 0, 0, t] * M)}

private theorem exists_left_inverse (B : Chart) (h : 0 < B.det) :
    ∃ A : Chart, 0 < A.det ∧ A * B = 1 := by
  refine ⟨B⁻¹, ?_, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.ne')⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_pos.mpr h

/-- A continuous family of frames reaching the central plane from strict cores.
This is a statement about actual four-by-eight matrices, before taking row spaces. -/
theorem LeadingBasis.exists_strict_path (hM : LeadingBasis M)
    (hW : PositiveWeights W) (hx : ∀ i, 0 < x i) (t : ℝ) :
    ∃ f : ℝ → Frame, Continuous f ∧
      f 0 = centerFrame (projected W x t (tailSum M (x 3))) ∧
      ∀ ε : ℝ, 0 < ε → f ε ∈ strictLift M x t := by
  obtain ⟨A, hA, hAB⟩ :=
    exists_left_inverse _ (hW.det_basisFactor (sourcePath W x t 0 * M))
  refine ⟨fun ε => A * (sourcePath W x t ε * M),
    continuous_const.matrix_mul ((continuous_sourcePath W x t).matrix_mul continuous_const),
    ?_, ?_⟩
  · change A * (sourcePath W x t 0 * M) = _
    rw [hM.endpoint, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  intro ε he
  refine ⟨scaledCircuit W 1 ε, scaledCircuit W 2 ε, A * rowScale W ε,
    hW.strictCore hx he, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos hA (hW.det_rowScale he)
  · change A * (sourcePath W x t ε * M) = _
    rw [sourcePath_eq W x t he.ne', Matrix.mul_assoc, Matrix.mul_assoc]

/-- No uniform small-opening assumption is needed for the frame degeneration. -/
theorem LeadingBasis.center_mem_closure (hM : LeadingBasis M)
    (hW : PositiveWeights W) (hx : ∀ i, 0 < x i) (t : ℝ) :
    centerFrame (projected W x t (tailSum M (x 3))) ∈ closure (strictLift M x t) := by
  obtain ⟨f, hc, he, ho⟩ := hM.exists_strict_path hW hx t
  rw [← he]
  refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] (0 : ℝ))
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ho ε hε

end Boundary.Reach
