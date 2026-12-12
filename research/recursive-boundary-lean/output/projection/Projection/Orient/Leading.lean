import Boundary.ExtendFrame
import Mathlib.Topology.Instances.Matrix

/-!
# A common row giving positive determinants after one rank drop

For every increasing m-tuple take its first omitted row d. Inserting that
row at position d is increasing. Earlier rows give zero determinants. A
single sufficiently small positive parameter therefore works for every
tuple when the new first row is the alternating sum with weights t^i.
-/

noncomputable section

namespace Boundary.Projective.Orient

open Set Filter Topology Matrix

attribute [local irreducible] Matrix.det

variable {n m : ℕ}

theorem leading_positive {a : Fin n → ℝ} {d : Fin n}
    (hp : 0 < a d) (hz : ∀ i < d, a i = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ i, t ^ i.val * a i := by
  let g (t : ℝ) := ∑ i, t ^ (i.val - d.val) * a i
  have h0 : g 0 = a d := by
    unfold g
    rw [Finset.sum_eq_single d]
    · simp
    · intro i _ h
      rcases lt_or_gt_of_ne h with hi|hi
      · rw [hz i hi,mul_zero]
      · rw [zero_pow (Nat.sub_ne_zero_of_lt hi),zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hc : Continuous g := by unfold g;fun_prop
  have hg : 0 < g 0 := h0.symm ▸ hp
  filter_upwards [self_mem_nhdsWithin,
    hc.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hg)] with t ht h
  convert mul_pos (pow_pos (show 0 < t from ht) d.val) h using 1
  change _ = t ^ d.val * g t
  unfold g
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_or_ge i d with hi|hi
  · rw [hz i hi,mul_zero,mul_zero,mul_zero]
  · rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi]

theorem first_missing {s : Fin m → Fin n} (hs : StrictMono s) (hm : m < n) :
    ∃ d : Fin n, (∀ i < d, i ∈ Set.range s) ∧
      ∃ u : Fin (m+1) → Fin n, StrictMono u ∧ ∃ j : Fin (m+1),
        u j = d ∧ u ∘ j.succAbove = s ∧ j.val = d.val := by
  classical
  let D := Finset.univ.filter (fun i => i ∉ Set.range s)
  have hn : D.Nonempty := by
    have h : ¬ Function.Surjective s := by
      intro h
      have ht := Fintype.card_le_of_surjective s h
      simp only [Fintype.card_fin] at ht
      exact hm.not_ge ht
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let d := D.min' hn
  have hd : d ∉ Set.range s := (Finset.mem_filter.mp (D.min'_mem hn)).2
  have hl (i : Fin n) (hi : i < d) : i ∈ Set.range s := by
    by_contra he
    exact hi.not_ge (D.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  obtain ⟨u,hu,j,hj,he⟩ := exists_insertion hs hd
  refine ⟨d,hl,u,hu,j,hj,he,?_⟩
  have him : (Finset.Iio j).image u = Finset.Iio d := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Iio.mpr ((hu (Finset.mem_Iio.mp ht)).trans_eq hj)
    · intro hi
      obtain ⟨a,rfl⟩ := hl i (Finset.mem_Iio.mp hi)
      have hlt : u (j.succAbove a) < u j := by
        rw [hj,← Function.comp_apply (f := u),he]
        exact Finset.mem_Iio.mp hi
      exact Finset.mem_image.mpr ⟨_,Finset.mem_Iio.mpr (hu.lt_iff_lt.mp hlt),congrFun he a⟩
  have hc := congrArg Finset.card him
  rwa [Finset.card_image_of_injective _ hu.injective,Fin.card_Iio,Fin.card_Iio] at hc

def stack (Z : Mat n (m+1) ℝ) (s : Fin m → Fin n) (r : Fin (m+1) → ℝ) :
    Mat (m+1) (m+1) ℝ := Matrix.of (Fin.cons r (fun i => Z (s i)))

theorem stack_det (Z : Mat n (m+1) ℝ) (s : Fin m → Fin n) (r : Fin (m+1) → ℝ) :
    (stack Z s r).det = ∑ j : Fin (m+1), (-1 : ℝ)^j.val * r j *
      (Z.submatrix s j.succAbove).det := by
  rw [Matrix.det_succ_row_zero]
  rfl

def rowDet (Z : Mat n (m+1) ℝ) (s : Fin m → Fin n) : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun r := (stack Z s r).det
  map_add' := by
    intro x y
    simp only [stack_det,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [stack_det,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {Z : Mat n (m+1) ℝ}

def extra (Z : Mat n (m+1) ℝ) (t : ℝ) := ∑ i : Fin n, t ^ i.val • ((-1 : ℝ)^i.val • Z.row i)

theorem extra_positive (hp : Positive Z) (hm : m < n) {s : Fin m → Fin n} (hs : StrictMono s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (stack Z s (extra Z t)).det := by
  obtain ⟨d,hl,u,hu,j,hj,he,hv⟩ := first_missing hs hm
  let a (i : Fin n) := rowDet Z s ((-1 : ℝ)^i.val • Z.row i)
  have hd : a d = (Z.submatrix u id).det := by
    unfold a
    rw [map_smul,smul_eq_mul]
    change (-1 : ℝ)^d.val * (stack Z s (Z.row d)).det = _
    rw [stack_det,Finset.mul_sum,Matrix.det_succ_row _ j]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : (Z.submatrix u id).submatrix j.succAbove i.succAbove =
        Z.submatrix s i.succAbove := by rw [Matrix.submatrix_submatrix,he];rfl
    rw [hm,submatrix_apply,hj,hv,pow_add]
    change _ = _ * Z d i * _
    rw [Matrix.row_apply]
    ring
  have hz (i : Fin n) (hi : i < d) : a i = 0 := by
    obtain ⟨l,hl⟩ := hl i hi
    unfold a
    rw [map_smul,smul_eq_mul]
    apply mul_eq_zero_of_right
    exact Matrix.det_zero_of_row_eq (M := stack Z s (Z.row i)) (Fin.succ_ne_zero l).symm
      (by subst i;rfl)
  have h := leading_positive (hd.symm ▸ hp u hu : 0 < a d) hz
  filter_upwards [h] with t ht
  change 0 < rowDet Z s (extra Z t)
  simp only [extra,map_sum,map_smul,smul_eq_mul]
  simpa only [a,map_smul,smul_eq_mul] using ht

theorem common_row (hp : Positive Z) (hm : m < n) :
    ∃ r, ∀ s : Fin m → Fin n, StrictMono s → 0 < (stack Z s r).det := by
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s : Fin m → Fin n,
      StrictMono s → 0 < (stack Z s (extra Z t)).det := by
    apply eventually_all.mpr
    intro s
    by_cases hs : StrictMono s
    · exact (extra_positive hp hm hs).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hs h).elim
  obtain ⟨t,ht⟩ := hall.exists
  exact ⟨extra Z t,ht⟩

end Boundary.Projective.Orient
