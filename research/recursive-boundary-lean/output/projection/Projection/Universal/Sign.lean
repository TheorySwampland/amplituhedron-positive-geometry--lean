import Boundary.Normalize
import Boundary.MinorCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complementary signs for every positive external matrix

After the first eight rows have been made the identity, the last
two rows have alternating signs. The two-by-two minors on adjacent
columns are strictly positive. Both statements use the signed
cofactor relation on nine rows.
-/

noncomputable section

namespace Boundary.Universal

open Matrix

attribute [local irreducible] Matrix.det normalized
set_option maxRecDepth 4096

variable {M : Data}

def relation (M : Data) (a b : ℝ) (j : Fin 10) :=
  if h : j.val < 8 then a * M 8 ⟨j.val,h⟩ + b * M 9 ⟨j.val,h⟩
  else if j.val = 8 then -a else -b

theorem sum_relation (hi : headBlock M = 1) (a b : ℝ) :
    ∑ j, relation M a b j • M j = 0 := by
  funext i
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have he (j : Fin 8) : M j.castSucc.castSucc i = if j = i then 1 else 0 := by
    change headBlock M j i = _
    rw [hi,Matrix.one_apply]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,Pi.zero_apply]
  rw [Fintype.sum_eq_single i]
  · simp [relation,i.isLt,show Fin.last 9 = (9 : Fin 10) by decide]
  · intro j hj
    rw [ite_eq_right hj,mul_zero]

theorem omit_relation (hi : headBlock M = 1) (a b : ℝ) (r : Fin 10)
    (hr : relation M a b r = 0) :
    ∑ j, (relation M a b ∘ r.succAbove) j • (M.submatrix r.succAbove id) j = 0 := by
  have h := sum_relation hi a b
  rw [Fin.sum_univ_succAbove _ r,hr,zero_smul,zero_add] at h
  exact h

theorem signed (hp : Positive M) (hi : headBlock M = 1) (i : Fin 8) (a b : ℝ) (r : Fin 10)
    (hr : relation M a b r = 0)
    (he : relation M a b (r.succAbove (Fin.last 8)) = -1)
    (hg : r.succAbove i.castSucc = i.castSucc.castSucc) :
    0 < (-1 : ℝ)^i.val * (-(a * M 8 i + b * M 9 i)) := by
  let N := M.submatrix r.succAbove id
  have hpos (j : Fin 9) : 0 < (N.submatrix j.succAbove id).det :=
    hp _ ((Fin.strictMono_succAbove r).comp (Fin.strictMono_succAbove j))
  have h := minor_of_row_relation _ _ (omit_relation hi a b r hr) i.castSucc (Fin.last 8)
  have ht : relation M a b i.castSucc.castSucc = a * M 8 i + b * M 9 i :=
    dite_eq_left i.isLt
  simp only [Function.comp_apply,he,hg,ht,Fin.val_last,Fin.val_castSucc,
    show (-1 : ℝ)^8 = 1 by norm_num,one_mul] at h
  have heq : (-1 : ℝ)^i.val * (-(a * M 8 i + b * M 9 i)) *
      (N.submatrix (Fin.last 8).succAbove id).det = (N.submatrix i.castSucc.succAbove id).det := by
    have h₂ : ((-1 : ℝ)^i.val)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
    change -1 * ((-1 : ℝ)^i.val * (N.submatrix i.castSucc.succAbove id).det) =
      (a * M 8 i + b * M 9 i) * (N.submatrix (Fin.last 8).succAbove id).det at h
    rw [mul_assoc,neg_mul,← h]
    linear_combination (N.submatrix i.castSucc.succAbove id).det * h₂
  exact pos_of_mul_pos_left (heq.symm ▸ hpos i.castSucc) (hpos _).le

theorem signs (hp : Positive M) (hi : headBlock M = 1) (i : Fin 8) :
    0 < (-1 : ℝ)^i.val * (-M 8 i) ∧ 0 < (-1 : ℝ)^i.val * (-M 9 i) := by
  constructor
  · simpa using signed hp hi i 1 0 (Fin.last 9) (by norm_num [relation])
      (by rw [Fin.succAbove_last];norm_num [relation]) (by rw [Fin.succAbove_last])
  · simpa using signed hp hi i 0 1 (Fin.last 8).castSucc (by norm_num [relation])
      (by rw [Fin.succAbove_castSucc_self];norm_num [relation])
      (Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last _)))

theorem adjacent (hp : Positive M) (hi : headBlock M = 1) (i : Fin 7) :
    0 < M 8 i.castSucc * M 9 i.succ - M 9 i.castSucc * M 8 i.succ := by
  let j := i.castSucc.castSucc
  let a := M 9 i.castSucc
  let b := -M 8 i.castSucc
  have hr : relation M a b j.castSucc = 0 := by
    simp only [relation,j,Fin.val_castSucc,dite_eq_left (show i.val < 8 from i.castSucc.isLt)]
    change a * M 8 i.castSucc + b * M 9 i.castSucc = 0
    unfold a b;ring
  let N := M.submatrix j.castSucc.succAbove id
  have hpos (s : Fin 9) : 0 < (N.submatrix s.succAbove id).det :=
    hp _ ((Fin.strictMono_succAbove j.castSucc).comp (Fin.strictMono_succAbove s))
  have h := minor_of_row_relation _ _ (omit_relation hi a b _ hr) j (Fin.last 8)
  have he : (relation M a b ∘ j.castSucc.succAbove) (Fin.last 8) = M 8 i.castSucc := by
    rw [Function.comp_apply,Fin.succAbove_castSucc_of_le _ _ j.le_last]
    norm_num [relation,b]
  have hj : (relation M a b ∘ j.castSucc.succAbove) j =
      M 9 i.castSucc * M 8 i.succ + -M 8 i.castSucc * M 9 i.succ := by
    rw [Function.comp_apply,Fin.succAbove_castSucc_self]
    exact dite_eq_left i.succ.isLt
  rw [he,hj,Fin.val_last,show (-1 : ℝ)^8 = 1 by norm_num,one_mul] at h
  have hu := (signs hp hi i.castSucc).1
  have hn : 0 < (M 8 i.castSucc * M 9 i.succ - M 9 i.castSucc * M 8 i.succ) *
      (N.submatrix (Fin.last 8).succAbove id).det := by
    rw [show M 8 i.castSucc * M 9 i.succ - M 9 i.castSucc * M 8 i.succ =
      -(M 9 i.castSucc * M 8 i.succ + -M 8 i.castSucc * M 9 i.succ) by ring,
      neg_mul,← h]
    change 0 < -(M 8 i.castSucc * ((-1 : ℝ)^i.castSucc.val * (N.submatrix j.succAbove id).det))
    convert mul_pos hu (hpos j) using 1
    ring
  exact pos_of_mul_pos_left hn (hpos _).le

end Boundary.Universal
