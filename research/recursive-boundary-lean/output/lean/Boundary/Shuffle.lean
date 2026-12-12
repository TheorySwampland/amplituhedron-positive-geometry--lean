import Boundary.Stack
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin

/-! # The sign of a physical shuffle

In the concatenation of an increasing four-set and two adjacent pairs, a
member of the first set crosses either both or neither member of each pair.
The product formula for the sign therefore gives +1, independently of the data.
-/

noncomputable section

namespace Boundary

open Finset

/-- Concatenate the two lists without sorting them. -/
def joinRows (T I : Fin 4 → Fin 10) (i : Fin 8) : Fin 10 :=
  Sum.elim T I ((finSumFinEquiv (m := 4) (n := 4)).symm i)

@[simp] lemma joinRows_left (T I : Fin 4 → Fin 10) (i : Fin 4) :
    joinRows T I (Fin.castAdd 4 i) = T i :=
  congrArg (Sum.elim T I) (finSumFinEquiv_symm_apply_castAdd (n := 4) i)

@[simp] lemma joinRows_right (T I : Fin 4 → Fin 10) (i : Fin 4) :
    joinRows T I (Fin.natAdd 4 i) = I i :=
  congrArg (Sum.elim T I) (finSumFinEquiv_symm_apply_natAdd (m := 4) i)

lemma joinRows_injective {T I : Fin 4 → Fin 10} (ht : StrictMono T)
    (hi : StrictMono I) (hd : ∀ i j, T i ≠ I j) : Function.Injective (joinRows T I) := by
  have he : Function.Injective (Sum.elim T I) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (ht.injective h)
    · exact (hd i j h).elim
    · exact (hd j i h.symm).elim
    · exact congrArg Sum.inr (hi.injective h)
  exact he.comp (finSumFinEquiv (m := 4) (n := 4)).symm.injective

/-- Any injective enumeration of an eight-set can be used to reindex a principal minor. -/
def indexEquiv (s : Finset (Fin 10)) (hs : s.card = 8)
    (u : Fin 8 → Fin 10) (hu : Function.Injective u) (hm : ∀ i, u i ∈ s) :
    Fin 8 ≃ ↥s :=
  Equiv.ofBijective (fun i => ⟨u i, hm i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hu (congrArg Subtype.val h), by simp [hs]⟩)

private lemma pair_sign (a b x : Fin 10) (hab : b.val = a.val + 1) (hx : x ≠ a) :
    (if x < a then (1 : ℤˣ) else -1) * (if x < b then (1 : ℤˣ) else -1) = 1 := by
  have hh : x < a ↔ x < b := by omega
  by_cases h : x < b <;> simp [hh, h]

private lemma sign_row {T I : Fin 4 → Fin 10} (ht : StrictMono T)
    (hi : TwoPairs I) (hd : ∀ i j, T i ≠ I j) (i : Fin 8) :
    (∏ j ∈ Ioi i, (if joinRows T I i < joinRows T I j then (1 : ℤˣ) else -1)) = 1 := by
  rw [← filter_lt_eq_Ioi, prod_filter, Fin.prod_univ_add (a := 4) (b := 4)]
  refine Fin.addCases (m := 4) (n := 4) (fun u => ?_) (fun u => ?_) i
  · have hleft : (∏ j : Fin 4,
        if Fin.castAdd 4 u < Fin.castAdd 4 j then
          (if joinRows T I (Fin.castAdd 4 u) < joinRows T I (Fin.castAdd 4 j)
            then (1 : ℤˣ) else -1) else 1) = 1 := by
      apply prod_eq_one
      intro j _
      by_cases h : Fin.castAdd 4 u < Fin.castAdd 4 j
      · simp only [ite_eq_left h, joinRows_left, ite_eq_left (ht (show u < j from h))]
      · exact ite_eq_right h
    rw [hleft, one_mul]
    have hul (j : Fin 4) : Fin.castAdd 4 u < Fin.natAdd 4 j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp only [ite_eq_left (hul _), joinRows_left, joinRows_right, Fin.prod_univ_four]
    rw [pair_sign (I 0) (I 1) (T u) hi.2.1 (hd u 0), one_mul]
    exact pair_sign (I 2) (I 3) (T u) hi.2.2 (hd u 2)
  · have hleft (j : Fin 4) : ¬Fin.natAdd 4 u < Fin.castAdd 4 j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp only [ite_eq_right (hleft _), prod_const_one, one_mul, joinRows_right]
    apply prod_eq_one
    intro j _
    by_cases h : Fin.natAdd 4 u < Fin.natAdd 4 j
    · have huj : u < j := by
        simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using h
      simp only [ite_eq_left h, ite_eq_left (hi.1 huj)]
    · exact ite_eq_right h

private lemma permuted_pos {m n : ℕ} {Z : Mat n m ℝ} (hZ : Positive Z)
    (u : Fin m → Fin n) (v : Fin m ↪o Fin n) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i, v (σ i) = u i) (hsign : σ.sign = 1) :
    0 < (Z.submatrix u id).det := by
  have heq : Z.submatrix u id = (Z.submatrix v id).submatrix σ id := by
    ext i j
    simp only [Matrix.submatrix_apply, hσ, id_eq]
  rw [heq, Matrix.det_permute, hsign, Units.val_one, Int.cast_one, one_mul]
  exact hZ v v.strictMono

-- Keep the elaborator away from the permutation expansion at size eight.
attribute [local irreducible] Matrix.det Positive

/-- Positive ordered maximal minors remain positive in the unsorted order
`T ++ I` when the second part consists of adjacent pairs. -/
lemma det_joinRows_pos {Z : Data} (hZ : Positive Z) {T I : Fin 4 → Fin 10}
    (ht : StrictMono T) (hi : TwoPairs I) (hd : ∀ i j, T i ≠ I j) :
    0 < (Z.submatrix (joinRows T I) id).det := by
  let u := joinRows T I
  have hu : Function.Injective u := joinRows_injective ht hi.1 hd
  let s := Finset.univ.image u
  have hs : s.card = 8 := by simp [s, card_image_of_injective _ hu]
  let e := indexEquiv s hs u hu (fun i => mem_image_of_mem _ (mem_univ i))
  let σ : Equiv.Perm (Fin 8) := e.trans (s.orderIsoOfFin hs).symm.toEquiv
  have hσ (i : Fin 8) : s.orderEmbOfFin hs (σ i) = joinRows T I i := by
    change ((s.orderIsoOfFin hs ((s.orderIsoOfFin hs).symm (e i))).val) = _
    rw [OrderIso.apply_symm_apply]
    rfl
  have hsign : σ.sign = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    apply prod_eq_one
    intro i _
    have hcmp (j : Fin 8) : σ i < σ j ↔ joinRows T I i < joinRows T I j := by
      rw [← hσ i, ← hσ j, OrderEmbedding.lt_iff_lt]
    simp only [hcmp]
    exact sign_row ht hi hd i
  exact permuted_pos (m := 8) (n := 10) hZ (joinRows T I) (s.orderEmbOfFin hs) σ hσ hsign

end Boundary
