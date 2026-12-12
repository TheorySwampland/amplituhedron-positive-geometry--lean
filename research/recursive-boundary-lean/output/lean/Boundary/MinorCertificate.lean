import Boundary.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded

/-!
# Relations among signed maximal minors

For an `(n+1) × n` matrix, a row relation determines the signed maximal minors
up to a common factor. No rank, division, or sign hypothesis is needed.
-/

namespace Boundary

open Matrix

/-- Compare the two cofactors by adjoining the `i`-th unit column
and replacing row `j` by the given relation. -/
theorem minor_of_row_relation {R : Type} [CommRing R] {n : ℕ}
    (M : Mat (n+1) n R) (c : Fin (n+1) → R)
    (hc : ∑ k, c k • M k = 0) (i j : Fin (n+1)) :
    c j * ((-1 : R) ^ i.val * (M.submatrix i.succAbove id).det) =
      (-1 : R) ^ j.val * c i * (M.submatrix j.succAbove id).det := by
  let A : Mat (n+1) (n+1) R := Matrix.of fun k =>
    Fin.cons (α := fun _ => R) (if k = i then 1 else 0) (M k)
  have tail (k : Fin (n+1)) :
      A.submatrix k.succAbove Fin.succ = M.submatrix k.succAbove id := by
    ext a b
    simp [A]
  have first : A.det = (-1 : R) ^ i.val * (M.submatrix i.succAbove id).det := by
    rw [det_succ_column_zero, Fintype.sum_eq_single i]
    · rw [tail]
      simp [A]
    · intro k hki
      simp [A, hki]
  have hzero : (∑ k, c k • A k) 0 = c i := by
    simp [Finset.sum_apply, A]
  have hsucc (l : Fin n) : (∑ k, c k • A k) l.succ = 0 := by
    simpa [Finset.sum_apply, A] using congrFun hc l
  rw [← first, ← smul_eq_mul, ← det_updateRow_sum A j c,
      det_succ_row _ j, Fintype.sum_eq_single 0]
  · rw [updateRow_self, hzero, submatrix_updateRow_succAbove, Fin.succAbove_zero, tail]
    simp
  · intro k hk
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    rw [updateRow_self, hsucc, mul_zero, zero_mul]

/-- Any increasing choice of `n` out of `n+2` rows is obtained by deleting two rows.
The deleted original indices are `i.castSucc` and `j.succ`, in increasing order. -/
theorem exists_omit_pair {n : ℕ} {s : Fin n → Fin (n+2)} (hs : StrictMono s) :
    ∃ i j : Fin (n+1), i ≤ j ∧ s = i.castSucc.succAbove ∘ j.succAbove := by
  have card : (Set.range s)ᶜ.ncard = 2 := by
    rw [Set.ncard_compl, Set.ncard_range_of_injective hs.injective]
    simp
  obtain ⟨p, q, hpq, hcomp⟩ := Set.ncard_eq_two.mp card
  obtain ⟨p, q, hpq, hcomp⟩ :
      ∃ p q, p < q ∧ (Set.range s)ᶜ = {p, q} := by
    rcases hpq.lt_or_gt with hp | hp
    · exact ⟨_, _, hp, hcomp⟩
    · exact ⟨_, _, hp, hcomp.trans (Set.pair_comm _ _)⟩
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hpq)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hpq)
  have hij := Fin.castSucc_lt_succ_iff.mp hpq
  have ht := (Fin.strictMono_succAbove i.castSucc).comp (Fin.strictMono_succAbove j)
  refine ⟨i, j, hij, (hs.range_inj_of_wellFoundedLT ht).mp ?_⟩
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_range s)
  · rintro _ ⟨k, rfl⟩
    by_contra h
    have hm : i.castSucc.succAbove (j.succAbove k) ∈ (Set.range s)ᶜ := h
    rw [hcomp, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h₁ | h₂
    · exact Fin.succAbove_ne _ _ h₁
    · rw [← Fin.succAbove_castSucc_of_le i j hij, Fin.succAbove_right_inj] at h₂
      exact Fin.succAbove_ne _ _ h₂
  · rw [Set.ncard_range_of_injective hs.injective, Set.ncard_range_of_injective ht.injective]

end Boundary
