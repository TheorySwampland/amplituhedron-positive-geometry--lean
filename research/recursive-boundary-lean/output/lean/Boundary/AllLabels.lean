import Boundary.OrderedSigns
import Boundary.PlanePoint

/-!
# Increasing Plücker labels separate real planes

Extend proportionality from the increasing minor labels to the redundant
coordinates used by the homogeneous closure, and identify the real row space.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Set Matrix

attribute [local irreducible] Matrix.det Matrix.inv

theorem strict_sort (I : Label) (hi : Function.Injective I) :
    ∃ J : Ordered, ∃ e : Equiv.Perm (Fin 4), I = J.val ∘ e := by
  let F := Finset.univ.image I
  have hF : F.card = 4 := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  let J := F.orderEmbOfFin hF
  have hs (i : Fin 4) : ∃ j, J j = I i := by
    change I i ∈ Set.range J
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem I (Finset.mem_univ _)
  choose σ hσ using hs
  have hσi : Function.Injective σ := fun i j he =>
    hi ((hσ i).symm.trans ((congrArg J he).trans (hσ j)))
  exact ⟨⟨J,J.strictMono⟩,Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσi),
    (funext hσ).symm⟩

theorem ordered_extend {A B : Frame} {c : ℝ}
    (he : orderedMinors A = c • orderedMinors B) : delta A = c • delta B := by
  funext I
  by_cases hi : Function.Injective I
  · obtain ⟨J,e,rfl⟩ := strict_sort I hi
    have hp (Z : Frame) : delta Z (J.val ∘ e) =
        (((Equiv.Perm.sign e : ℤ) : ℝ)) * orderedMinors Z J :=
      Matrix.det_permute' e (Z.submatrix id J.val)
    rw [Pi.smul_apply,smul_eq_mul,hp,hp,he,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
    have hz (C : Frame) : delta C I = 0 :=
      Matrix.det_zero_of_column_eq hne (by intro k; simp [hij])
    rw [Pi.smul_apply, hz, hz, smul_zero]

theorem full_of_dimension {A : Frame} (h : Module.finrank ℝ (rowSpace A) = 4) :
    Full (toComplex A) := by
  rw [rowSpace,Matrix.finrank_span_range_row] at h
  obtain ⟨I,_,hi⟩ := (rank_iff_ordered_minor A).mp h
  exact (full_iff_pivot A).mpr ⟨I,hi⟩

theorem rowSpace_eq_ordered {A B : Frame}
    (ha : Module.finrank ℝ (rowSpace A) = 4)
    (hb : Module.finrank ℝ (rowSpace B) = 4) :
    rowSpace A = rowSpace B ↔ ∃ c : ℝ, c ≠ 0 ∧ orderedMinors A = c • orderedMinors B := by
  constructor
  · intro he
    obtain ⟨U,hu⟩ := rowSpace_le_iff.mp he.le
    have hp : orderedMinors A = U.det • orderedMinors B := by
      rw [← hu]
      exact funext fun J => Matrix.det_mul U (B.submatrix id J.val)
    refine ⟨U.det,?_,hp⟩
    intro hz
    exact ordered_nonzero A ⟨_,ha⟩ rfl (by rw [hp,hz,zero_smul])
  · rintro ⟨c,hc,he⟩
    apply (same_plane_iff (full_of_dimension ha) (full_of_dimension hb)).mpr
    apply (homogeneousAt_eq_iff (full_of_dimension hb)).mpr
    refine ⟨Complex.ofReal c,Complex.ofReal_ne_zero.mpr hc,?_⟩
    funext I
    rw [Pi.smul_apply,smul_eq_mul,delta_complex,delta_complex,ordered_extend he,
      Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]

end Boundary.Pivot.Plucker
