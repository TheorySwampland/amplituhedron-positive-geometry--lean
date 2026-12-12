import Projection.Orient.Leading
import Projection.Grass.Chart

/-!
# A target basis whose first chosen columns are positive data of rank k

Reduce the number of columns by one, change basis, and iterate. For every
nonnegative full source, a single pivot in the resulting basis is strictly
positive by Cauchy–Binet. This holds simultaneously on the whole image.
-/

noncomputable section

namespace Boundary.Projective.Orient

open Set Matrix

attribute [local irreducible] Matrix.det Matrix.inv

variable {k m n : ℕ}

theorem remove_first (A : Mat (m+1) (m+1) ℝ)
    (h : ∀ j, A 0 j = if 0 = j then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero,Finset.sum_eq_single 0]
  · rw [h,ite_eq_left rfl,Fin.val_zero,pow_zero,one_mul,one_mul,Fin.succAbove_zero]
  · intro j _ hj
    rw [h,ite_eq_right hj.symm,mul_zero,zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

def tailBlock (Z : Mat n (m+1) ℝ) : Mat n m ℝ := Z.submatrix id Fin.succ

theorem reduce_one {Z : Mat n (m+1) ℝ} (hp : Positive Z) (hm : m+1 ≤ n) :
    ∃ B : Mat (m+1) (m+1) ℝ, B.det ≠ 0 ∧ Positive (tailBlock (Z * B)) := by
  obtain ⟨r,hr⟩ := common_row hp hm
  let I := Fin.castLE (Nat.le_of_succ_le hm)
  let A := stack Z I r
  have ha : 0 < A.det := hr I (fun _ _ h => h)
  have hu := isUnit_iff_ne_zero.mpr ha.ne'
  have hb : 0 < A⁻¹.det := pos_of_mul_pos_left
    (show 0 < A⁻¹.det * A.det by rw [det_nonsing_inv_mul_det _ hu];exact zero_lt_one) ha.le
  refine ⟨A⁻¹,hb.ne',fun s hs => ?_⟩
  have he (j : Fin (m+1)) : (stack Z s r * A⁻¹) 0 j = if 0 = j then 1 else 0 := by
    calc
      _ = (A * A⁻¹) 0 j := rfl
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hu,Matrix.one_apply]
  have ht : 0 < (stack Z s r * A⁻¹).det := by
    rw [det_mul]
    exact mul_pos (hr s hs) hb
  rw [remove_first _ he] at ht
  exact ht

def augment (C : Mat m m ℝ) : Mat (m+1) (m+1) ℝ :=
  Matrix.of (Fin.cons (fun j => if 0 = j then 1 else 0)
    (fun i => Fin.cons (0 : ℝ) (C.row i)))

theorem augment_det (C : Mat m m ℝ) : (augment C).det = C.det :=
  remove_first (augment C) (fun _ => rfl)

theorem tailBlock_mul (Z : Mat n (m+1) ℝ) (C : Mat m m ℝ) :
    tailBlock (Z * augment C) = tailBlock Z * C := by
  ext i j
  change (Z * augment C) i j.succ = _
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [augment,of_apply,Fin.cons_zero,Fin.cons_succ,
    Ne.symm (Fin.succ_ne_zero j),ite_false,mul_zero,zero_add]
  rfl

theorem positive_projection (hkm : k ≤ m) (hmn : m ≤ n) {Z : Mat n m ℝ} (hp : Positive Z) :
    ∃ (B : Mat m m ℝ) (s : Fin k → Fin m), B.det ≠ 0 ∧ Function.Injective s ∧
      Positive ((Z * B).submatrix id s) := by
  induction m, hkm using Nat.le_induction with
  | base =>
    exact ⟨1,id,by rw [det_one];exact one_ne_zero,Function.injective_id,by rw [Matrix.mul_one];exact hp⟩
  | succ m hm ih =>
    obtain ⟨B,hB,hpos⟩ := reduce_one hp hmn
    obtain ⟨C,s,hC,hs,hZ⟩ := ih (Nat.le_of_succ_le hmn) hpos
    refine ⟨B * augment C,Fin.succ ∘ s,?_,Fin.succ_injective _ |>.comp hs,?_⟩
    · rw [Matrix.det_mul,augment_det]
      exact mul_ne_zero hB hC
    · rw [← Matrix.mul_assoc]
      rw [← tailBlock_mul] at hZ
      exact hZ

theorem common_pivot {Z : Mat n (k+4) ℝ} (hn : k+4 ≤ n) (hp : Positive Z) :
    ∃ (B : Mat (k+4) (k+4) ℝ) (e : Positions k), B.det ≠ 0 ∧
      ∀ C : Mat k n ℝ, SourceFrame C → 0 < minors (C * Z * B) (Chart.pivot e) := by
  obtain ⟨B,s,hB,hs,hz⟩ := positive_projection (Nat.le_add_right k 4) hn hp
  obtain ⟨e,rfl⟩ := Chart.extend_tuple s hs
  refine ⟨B,e,hB,fun C hc => ?_⟩
  rw [Matrix.mul_assoc]
  exact square_product_pos hc hz

end Boundary.Projective.Orient
