import Boundary.MinorCertificate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Endpoint cofactor coordinates for corank two

The two sets of maximal minors at the first and last omitted labels
give a positive, ordered chart for the sign-corrected row relations.
This draft targets the normalized-kernel step of the all-data variant.
-/

noncomputable section

namespace Boundary.Gale

open Matrix

private theorem cofactor_relation {n : ℕ} (M : Mat (n+1) n ℝ) :
    ∑ i, ((-1 : ℝ) ^ i.val * (M.submatrix i.succAbove id).det) • M i = 0 := by
  funext j
  let A : Mat (n+1) (n+1) ℝ := Matrix.of fun i =>
    Fin.cons (α := fun _ => ℝ) (M i j) (M i)
  have hA : A.det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm (by intro i; simp [A])
  rw [Matrix.det_succ_column_zero] at hA
  rw [Finset.sum_apply]
  change _ = (0 : ℝ)
  rw [← hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : A.submatrix i.succAbove Fin.succ = M.submatrix i.succAbove id := by
    ext k l
    simp [A]
  rw [he]
  simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply, Fin.cons_zero]
  ring

variable {n : ℕ}

def minor (Z : Mat (n+2) n ℝ) (r : Fin (n+2)) (i : Fin (n+1)) : ℝ :=
  ((Z.submatrix r.succAbove id).submatrix i.succAbove id).det

theorem minor_pos {Z : Mat (n+2) n ℝ} (hZ : Positive Z) (r : Fin (n+2)) (i : Fin (n+1)) :
    0 < minor Z r i :=
  hZ _ ((Fin.strictMono_succAbove r).comp (Fin.strictMono_succAbove i))

/-- A cofactor vector with entry zero at the deleted row. -/
def rel (Z : Mat (n+2) n ℝ) (r : Fin (n+2)) : Fin (n+2) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) r 0 (fun i => (-1 : ℝ) ^ i.val * minor Z r i)

theorem rel_spec (Z : Mat (n+2) n ℝ) (r : Fin (n+2)) :
    ∑ k, rel Z r k • Z k = 0 := by
  rw [Fin.sum_univ_succAbove _ r]
  simp only [rel, Fin.insertNth_apply_same, zero_smul, zero_add, Fin.insertNth_apply_succAbove]
  exact cofactor_relation (Z.submatrix r.succAbove id)

private theorem sign_sq (k : ℕ) : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Corrected coefficients of the relation vanishing at the last row. -/
def u (Z : Mat (n+2) n ℝ) (i : Fin (n+2)) : ℝ :=
  (-1 : ℝ) ^ i.val * rel Z (Fin.last (n+1)) i

/-- Corrected coefficients of the relation vanishing at the first row. -/
def v (Z : Mat (n+2) n ℝ) (i : Fin (n+2)) : ℝ :=
  -((-1 : ℝ) ^ i.val * rel Z 0 i)

theorem u_last (Z : Mat (n+2) n ℝ) : u Z (Fin.last (n+1)) = 0 := by
  simp only [u, rel, Fin.insertNth_apply_same, mul_zero]

theorem v_zero (Z : Mat (n+2) n ℝ) : v Z 0 = 0 := by
  simp only [v, rel, Fin.insertNth_apply_same, mul_zero, neg_zero]

theorem u_castSucc (Z : Mat (n+2) n ℝ) (i : Fin (n+1)) :
    u Z i.castSucc = minor Z (Fin.last (n+1)) i := by
  unfold u
  rw [Fin.val_castSucc, ← Fin.succAbove_last_apply i, rel, Fin.insertNth_apply_succAbove,
    ← mul_assoc, sign_sq, one_mul]

theorem v_succ (Z : Mat (n+2) n ℝ) (i : Fin (n+1)) :
    v Z i.succ = minor Z 0 i := by
  unfold v
  rw [Fin.val_succ, ← Fin.zero_succAbove i, rel, Fin.insertNth_apply_succAbove, pow_succ]
  linear_combination minor Z 0 i * sign_sq i.val

theorem u_castSucc' (Z : Mat (n+2) n ℝ) (i : Fin (n+1)) :
    u Z i.castSucc = minor Z i.castSucc (Fin.last n) := by
  rw [u_castSucc]
  unfold minor
  congr 1
  ext k l
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.castSucc_succAbove_castSucc]

theorem sum_pos {Z : Mat (n+2) n ℝ} (hZ : Positive Z) (i : Fin (n+2)) :
    0 < u Z i + v Z i := by
  by_cases h : i = Fin.last (n+1)
  · subst i
    rw [u_last, zero_add, ← Fin.succ_last, v_succ]
    exact minor_pos hZ _ _
  have hu : 0 < u Z i := by
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h
    rw [u_castSucc]
    exact minor_pos hZ _ _
  by_cases h0 : i = 0
  · simpa [h0, v_zero] using hu
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h0
  rw [v_succ]
  exact add_pos hu (minor_pos hZ _ _)

theorem u_spec (Z : Mat (n+2) n ℝ) :
    ∑ i, ((-1 : ℝ) ^ i.val * u Z i) • Z i = 0 := by
  simp only [u, ← mul_assoc, sign_sq, one_mul]
  exact rel_spec _ _

theorem v_spec (Z : Mat (n+2) n ℝ) :
    ∑ i, ((-1 : ℝ) ^ i.val * v Z i) • Z i = 0 := by
  simp only [v, mul_neg, ← mul_assoc, sign_sq, one_mul, neg_smul, Finset.sum_neg_distrib,
    rel_spec, neg_zero]

def cross (Z : Mat (n+2) n ℝ) (a b : Fin (n+2)) : ℝ :=
  u Z a * v Z b - v Z a * u Z b

private theorem cross_spec (Z : Mat (n+2) n ℝ) (a : Fin (n+2)) :
    ∑ k, ((-1 : ℝ) ^ k.val * cross Z a k) • Z k = 0 := by
  have hr (k : Fin (n+2)) :
      ((-1 : ℝ) ^ k.val * cross Z a k) • Z k =
        u Z a • (((-1 : ℝ) ^ k.val * v Z k) • Z k) -
        v Z a • (((-1 : ℝ) ^ k.val * u Z k) • Z k) := by
    funext j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross]
    ring
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    v_spec, u_spec, smul_zero, smul_zero, sub_zero]

/-- Signed complementary Plücker identity with a fixed positive factor. -/
theorem cross_eq {Z : Mat (n+2) n ℝ} (hZ : Positive Z) (i j : Fin (n+1)) (h : i ≤ j) :
    cross Z i.castSucc j.succ = v Z (Fin.last (n+1)) * minor Z i.castSucc j := by
  let c : Fin (n+2) → ℝ := fun k => (-1 : ℝ) ^ k.val * cross Z i.castSucc k
  have hc : ∑ k, c k • Z k = 0 := cross_spec Z _
  have hz : c i.castSucc = 0 := by simp [c, cross, mul_comm]
  rw [Fin.sum_univ_succAbove _ i.castSucc, hz, zero_smul, zero_add] at hc
  have hr := minor_of_row_relation (Z.submatrix i.castSucc.succAbove id)
    (c ∘ i.castSucc.succAbove) hc j (Fin.last n)
  have cv : (c ∘ i.castSucc.succAbove) (Fin.last n) =
      (-1 : ℝ) ^ (n+1) * (minor Z i.castSucc (Fin.last n) * v Z (Fin.last (n+1))) := by
    rw [Function.comp_apply, Fin.succAbove_castSucc_of_le i (Fin.last n) i.le_last, Fin.succ_last]
    simp only [c, cross, u_last, u_castSucc', mul_zero, sub_zero, Fin.val_last]
  have cj : (c ∘ i.castSucc.succAbove) j =
      (-1 : ℝ) ^ (j.val+1) * cross Z i.castSucc j.succ := by
    rw [Function.comp_apply, Fin.succAbove_castSucc_of_le _ _ h]
    rfl
  rw [cv, cj, Fin.val_last, pow_succ, pow_succ] at hr
  apply mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
      (pow_ne_zero j.val (by norm_num : (-1 : ℝ) ≠ 0)))
    (minor_pos hZ i.castSucc (Fin.last n)).ne')
  simp only [minor] at hr ⊢
  linear_combination hr

theorem cross_pos {Z : Mat (n+2) n ℝ} (hZ : Positive Z) {i j : Fin (n+2)}
    (hij : i < j) : 0 < cross Z i j := by
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hij)
  rw [cross_eq hZ _ _ (Fin.castSucc_lt_succ_iff.mp hij), ← Fin.succ_last, v_succ]
  exact mul_pos (minor_pos hZ _ _) (minor_pos hZ _ _)

def scale (Z : Mat (n+2) n ℝ) (i : Fin (n+2)) := u Z i + v Z i

def slope (Z : Mat (n+2) n ℝ) (i : Fin (n+2)) := v Z i / scale Z i

theorem slope_strict {Z : Mat (n+2) n ℝ} (hZ : Positive Z) :
    StrictMono (slope Z) := by
  intro i j hij
  rw [slope, slope, div_lt_div_iff₀ (sum_pos hZ i) (sum_pos hZ j)]
  have hc := cross_pos hZ hij
  simp only [scale, cross] at hc ⊢
  linear_combination hc

/-- The affine coordinate formula for arbitrary positive data. -/
def pencil (Z : Mat (n+2) n ℝ) (a b : ℝ) (i : Fin (n+2)) :=
  (-1 : ℝ) ^ i.val * scale Z i * (b - slope Z i * a)

theorem pencil_row {Z : Mat (n+2) n ℝ} (hZ : Positive Z) (a b : ℝ) (i : Fin (n+2)) :
    pencil Z a b i = b * ((-1 : ℝ) ^ i.val * u Z i) +
        (b-a) * ((-1 : ℝ) ^ i.val * v Z i) := by
  unfold pencil slope
  have h : scale Z i ≠ 0 := (sum_pos hZ i).ne'
  field_simp
  unfold scale
  ring

theorem pencil_spec {Z : Mat (n+2) n ℝ} (hZ : Positive Z) (a b : ℝ) :
    ∑ k, pencil Z a b k • Z k = 0 := by
  have he (i : Fin (n+2)) :
      pencil Z a b i • Z i =
        b • (((-1 : ℝ) ^ i.val * u Z i) • Z i) +
          (b-a) • (((-1 : ℝ) ^ i.val * v Z i) • Z i) := by
    rw [pencil_row hZ, add_smul, mul_smul b, mul_smul (b-a)]
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    u_spec, v_spec, smul_zero, smul_zero, add_zero]

private theorem zero_of_endpoints {Z : Mat (n+2) n ℝ} (hZ : Positive Z)
    {w : Fin (n+2) → ℝ} (hw : ∑ i, w i • Z i = 0)
    (h0 : w 0 = 0) (hl : w (Fin.last (n+1)) = 0) : w = 0 := by
  let f : Fin n → Fin (n+2) := fun i => i.castSucc.succ
  have hf : StrictMono f := fun _ _ h => Fin.succ_lt_succ_iff.mpr h
  have he : (w ∘ f) ᵥ* (Z.submatrix f id) = 0 := by
    rw [Fin.sum_univ_succ, h0, zero_smul, zero_add, Fin.sum_univ_castSucc, Fin.succ_last,
      hl, zero_smul, add_zero] at hw
    rw [Matrix.vecMul_eq_sum]
    exact hw
  have hm := Matrix.eq_zero_of_vecMul_eq_zero (hZ f hf).ne' he
  funext i
  by_cases h : i = 0
  · subst i
    exact h0
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
  by_cases h : i = Fin.last n
  · subst i
    rw [Fin.succ_last]
    exact hl
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last h
  exact congrFun hm i

theorem exists_pencil {Z : Mat (n+2) n ℝ} (hZ : Positive Z)
    (w : Fin (n+2) → ℝ) (hw : ∑ i, w i • Z i = 0) :
    ∃ a b, w = pencil Z a b := by
  let k := Fin.last (n+1)
  have hu : 0 < u Z 0 := by simpa [v_zero] using sum_pos hZ 0
  have hv : 0 < v Z k := by simpa [k, u_last] using sum_pos hZ k
  let b := w 0 / u Z 0
  let c := w k / ((-1 : ℝ) ^ k.val * v Z k)
  have hc : ((-1 : ℝ) ^ k.val * v Z k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hv.ne'
  refine ⟨b - c, b, sub_eq_zero.mp (zero_of_endpoints hZ ?_ ?_ ?_)⟩
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hw, pencil_spec hZ, sub_zero]
  · simp [pencil_row hZ, v_zero, b, hu.ne']
  · change w k - pencil Z (b - c) b k = 0
    rw [pencil_row hZ, show u Z k = 0 from u_last Z, mul_zero, mul_zero, zero_add,
      sub_sub_cancel, show c * ((-1 : ℝ) ^ k.val * v Z k) = w k by
        exact div_mul_cancel₀ _ hc, sub_self]

/-- The positive affine parameters exhaust the row kernel. -/
theorem kernel_coordinates {Z : Mat (n+2) n ℝ} (hZ : Positive Z) :
    ∃ α s : Fin (n+2) → ℝ, (∀ i, 0 < α i) ∧ StrictMono s ∧
      ∀ w : Fin (n+2) → ℝ, (∑ i, w i • Z i = 0) ↔
        ∃ a b : ℝ, ∀ i, w i = (-1 : ℝ) ^ i.val * α i * (b - s i * a) := by
  refine ⟨scale Z, slope Z, sum_pos hZ, slope_strict hZ, fun w => ?_⟩
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := exists_pencil hZ w h
    exact ⟨a, b, fun _ => rfl⟩
  · rintro ⟨a, b, h⟩
    rw [show w = pencil Z a b from funext h]
    exact pencil_spec hZ a b

end Boundary.Gale
