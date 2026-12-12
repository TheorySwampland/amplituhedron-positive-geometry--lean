import Boundary.FrameRank
import Mathlib.Order.Interval.Finset.Fin

/-!
# Extending a nonnegative frame by one coordinate row

Take the least column d that can be omitted by a positive maximal minor.
Every earlier column is forced in every nonzero ordered maximal minor.
Consequently a new first row supported at d has the same cofactor sign
in every nonvanishing expansion. Correct that sign once, and iterate.
Only maximal minors of the original frame are constrained.
-/

noncomputable section

namespace Boundary

open Finset Matrix

attribute [local irreducible] Matrix.det

variable {k n : ℕ}

def CanOmit (C : Mat k n ℝ) (d : Fin n) : Prop :=
  ∃ t : Fin k → Fin n, StrictMono t ∧ 0 < (C.submatrix id t).det ∧ d ∉ Set.range t

theorem first_omission {C : Mat k n ℝ} (hc : SourceFrame C) (hkn : k < n) :
    ∃ d, CanOmit C d ∧ ∀ i < d, ¬ CanOmit C i := by
  classical
  let D := Finset.univ.filter (CanOmit C)
  have hn : D.Nonempty := by
    obtain ⟨t,ht,hp⟩ := hc.2
    have hns : ¬ Function.Surjective t := by
      intro h
      have hle := Fintype.card_le_of_surjective t h
      rw [Fintype.card_fin,Fintype.card_fin] at hle
      exact hkn.not_ge hle
    simp only [Function.Surjective,not_forall,not_exists] at hns
    obtain ⟨d,hd⟩ := hns
    exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,hp,fun ⟨i,hi⟩ => hd i hi⟩⟩
  exact ⟨D.min' hn,(Finset.mem_filter.mp (D.min'_mem hn)).2,fun i hi h =>
    hi.not_ge (D.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩

theorem forced_index {C : Mat k n ℝ} {s : Fin (k+1) → Fin n} (hs : StrictMono s)
    (j : Fin (k+1)) (hm : ∀ i < s j, ¬ CanOmit C i)
    (hp : 0 < (C.submatrix id (s ∘ j.succAbove)).det) : j.val = (s j).val := by
  have him : (Finset.Iio j).image s = Finset.Iio (s j) := by
    ext i
    constructor
    · intro hi
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Iio.mpr (hs (Finset.mem_Iio.mp hl))
    · intro hi
      have hii := Finset.mem_Iio.mp hi
      have he : i ∈ Set.range (s ∘ j.succAbove) := by
        by_contra hn
        exact hm i hii ⟨_,hs.comp (Fin.strictMono_succAbove j),hp,hn⟩
      obtain ⟨l,rfl⟩ := he
      exact Finset.mem_image.mpr ⟨_,Finset.mem_Iio.mpr (hs.lt_iff_lt.mp hii),rfl⟩
  have he := congrArg Finset.card him
  rwa [Finset.card_image_of_injective _ hs.injective,Fin.card_Iio,Fin.card_Iio] at he

def prepend (C : Mat k n ℝ) (d : Fin n) : Mat (k+1) n ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin n → ℝ)
    (fun j => if j = d then (-1 : ℝ)^d.val else 0) C.row)

theorem prepend_minor (C : Mat k n ℝ) (d : Fin n) (s : Fin (k+1) → Fin n) :
    ((prepend C d).submatrix id s).det =
      ∑ j : Fin (k+1), (-1 : ℝ)^j.val * (if s j = d then (-1 : ℝ)^d.val else 0) *
        (C.submatrix id (s ∘ j.succAbove)).det := by
  rw [Matrix.det_succ_row_zero]
  rfl

theorem prepend_hit {C : Mat k n ℝ} (hc : Nonnegative C) {d : Fin n}
    (hm : ∀ i < d, ¬ CanOmit C i) {s : Fin (k+1) → Fin n} (hs : StrictMono s)
    {j : Fin (k+1)} (hj : s j = d) :
    ((prepend C d).submatrix id s).det = (C.submatrix id (s ∘ j.succAbove)).det := by
  rw [prepend_minor,Finset.sum_eq_single j]
  · rw [ite_eq_left hj]
    rcases (hc _ (hs.comp (Fin.strictMono_succAbove j))).eq_or_lt with h|h
    · rw [← h,mul_zero]
    · subst d
      rw [forced_index hs j hm h,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  · intro i _ hi
    rw [ite_eq_right (fun hk => hi (hs.injective (hk.trans hj.symm))),mul_zero,zero_mul]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem exists_insertion {t : Fin k → Fin n} (ht : StrictMono t)
    {d : Fin n} (hd : d ∉ Set.range t) :
    ∃ s : Fin (k+1) → Fin n, StrictMono s ∧ ∃ j : Fin (k+1), s j = d ∧ s ∘ j.succAbove = t := by
  let F := Finset.univ.image t
  have hF : F.card = k := by rw [Finset.card_image_of_injective _ ht.injective,
    Finset.card_univ,Fintype.card_fin]
  have hnot : d ∉ F := fun h => hd (by
    obtain ⟨i,-,hi⟩ := Finset.mem_image.mp h
    exact ⟨i,hi⟩)
  let G := insert d F
  have hg : G.card = k+1 := (Finset.card_insert_of_notMem hnot).trans (congrArg (· + 1) hF)
  let s := G.orderEmbOfFin hg
  have hd' : d ∈ Set.range s := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_self _ _
  obtain ⟨j,hj⟩ := hd'
  refine ⟨s,s.strictMono,j,hj,?_⟩
  have hmem (i : Fin k) : (s ∘ j.succAbove) i ∈ F := by
    have hi : s (j.succAbove i) ∈ G := G.orderEmbOfFin_mem hg _
    exact (Finset.mem_insert.mp hi).resolve_left
      (fun he => Fin.succAbove_ne j i (s.injective (he.trans hj.symm)))
  exact (Finset.orderEmbOfFin_unique hF hmem (s.strictMono.comp (Fin.strictMono_succAbove _))).trans
    (Finset.orderEmbOfFin_unique hF (fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)) ht).symm

theorem extend_frame {C : Mat k n ℝ} (hc : SourceFrame C) (hkn : k < n) :
    ∃ d, SourceFrame (prepend C d) := by
  obtain ⟨d,⟨t,ht,hpos,hd⟩,hm⟩ := first_omission hc hkn
  refine ⟨d,?_,?_⟩
  · intro s hs
    by_cases h : ∃ j, s j = d
    · obtain ⟨j,hj⟩ := h
      rw [prepend_hit hc.1 hm hs hj]
      exact hc.1 _ (hs.comp (Fin.strictMono_succAbove _))
    · rw [prepend_minor]
      exact Finset.sum_nonneg (fun j _ => by simp only [ite_eq_right (not_exists.mp h j),
        mul_zero,zero_mul,le_refl])
  · obtain ⟨s,hs,j,hj,he⟩ := exists_insertion ht hd
    exact ⟨s,hs,by rw [prepend_hit hc.1 hm hs hj,he]; exact hpos⟩

end Boundary
