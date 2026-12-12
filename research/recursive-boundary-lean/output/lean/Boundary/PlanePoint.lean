import Boundary.RealPoint

/-!
# Real four-planes and projective points with real Plücker ratios

The projective point is specified by homogeneous equations. Choosing a
frame is only used to construct a set-theoretic equivalence. The topology
on planes remains the real quotient topology throughout.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix Set MvPolynomial

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

theorem homogeneousAt_mul_real (A : Frame) (U : Chart) (hu : U.det ≠ 0) :
    homogeneousAt (toComplex (U * A)) = homogeneousAt (toComplex A) := by
  have hn : (U.map Complex.ofRealHom).det ≠ 0 :=
    fun he => Complex.ofReal_ne_zero.mpr hu ((Complex.ofRealHom.map_det U).trans he)
  ext F
  have he : toComplex (U * A) = U.map Complex.ofRealHom * toComplex A := Matrix.map_mul
  rw [he]
  constructor
  · rintro ⟨⟨d,hf⟩,hh⟩
    rw [delta_mul_left, hf.eval_smul] at hh
    exact ⟨⟨d,hf⟩, (mul_eq_zero.mp hh).resolve_left (pow_ne_zero d hn)⟩
  · rintro ⟨⟨d,hf⟩,hh⟩
    exact ⟨⟨d,hf⟩, by rw [delta_mul_left, hf.eval_smul, hh, mul_zero]⟩

theorem full_iff_pivot (Y : Frame) : Full (toComplex Y) ↔ ∃ I, (Y.submatrix id I).det ≠ 0 := by
  unfold Full
  exact exists_congr fun I => by rw [delta_complex, Complex.ofReal_ne_zero]; rfl

theorem equal_normalized {A D : Frame} {I : Label}
    (ha : A.submatrix id I = 1) (hd : D.submatrix id I = 1)
    (he : homogeneousAt (toComplex A) = homogeneousAt (toComplex D)) : A = D := by
  have ha' : delta (toComplex A) I = 1 := by
    rw [delta_complex, delta, ha, Matrix.det_one, Complex.ofReal_one]
  have hd' : delta (toComplex D) I = 1 := by
    rw [delta_complex, delta, hd, Matrix.det_one, Complex.ofReal_one]
  obtain ⟨t,-,ht⟩ := (homogeneousAt_eq_iff ⟨I,hd'.trans_ne one_ne_zero⟩).mp he
  have ht' : t = 1 := by
    have hi := congrFun ht I
    rw [ha', Pi.smul_apply, smul_eq_mul, hd', mul_one] at hi
    exact hi.symm
  rw [ht', one_smul] at ht
  ext i j
  have hh := congrFun ht (Function.update I i j)
  rw [delta_complex, delta_complex, delta_of_identity_block ha, delta_of_identity_block hd] at hh
  exact Complex.ofReal_injective hh

theorem same_plane_iff {A D : Frame} (ha : Full (toComplex A)) (hd : Full (toComplex D)) :
    rowSpace A = rowSpace D ↔ homogeneousAt (toComplex A) = homogeneousAt (toComplex D) := by
  constructor
  · intro he
    obtain ⟨U,hu⟩ := rowSpace_le_iff.mp he.le
    obtain ⟨I,hI⟩ := (full_iff_pivot A).mp ha
    rw [← hu] at hI
    change (U * D.submatrix id I).det ≠ 0 at hI
    rw [Matrix.det_mul] at hI
    rw [← hu]
    exact homogeneousAt_mul_real D U (mul_ne_zero_iff.mp hI).1
  · intro he
    obtain ⟨I,hI⟩ := (full_iff_pivot D).mp hd
    have hi : (A.submatrix id I).det ≠ 0 := by
      obtain ⟨t,ht,h⟩ := (homogeneousAt_eq_iff hd).mp he
      apply Complex.ofReal_ne_zero.mp
      change Complex.ofReal (delta A I) ≠ 0
      rw [← delta_complex, h, Pi.smul_apply, smul_eq_mul, delta_complex]
      exact mul_ne_zero ht (Complex.ofReal_ne_zero.mpr hI)
    let P := A.submatrix id I
    let Q := D.submatrix id I
    have hp : IsUnit P.det := isUnit_iff_ne_zero.mpr hi
    have hq : IsUnit Q.det := isUnit_iff_ne_zero.mpr hI
    have hm : P⁻¹.det ≠ 0 := (P.isUnit_nonsing_inv_det hp).ne_zero
    have hn : Q⁻¹.det ≠ 0 := (Q.isUnit_nonsing_inv_det hq).ne_zero
    have hk : P⁻¹ * A = Q⁻¹ * D := by
      apply equal_normalized (I := I)
      · exact Matrix.nonsing_inv_mul P hp
      · exact Matrix.nonsing_inv_mul Q hq
      · rw [homogeneousAt_mul_real _ _ hm, homogeneousAt_mul_real _ _ hn, he]
    rw [← rowSpace_mul_left _ A hm, ← rowSpace_mul_left _ D hn, hk]

namespace ProjectivePoint

variable {V : Set CFrame} {B : Mat 8 8 ℝ}

def IsReal (x : ProjectivePoint V) : Prop :=
  ∃ Y ∈ V, Full Y ∧ RealRatios Y ∧ x.conditions = homogeneousAt Y

def Matches (B : Mat 8 8 ℝ) (p : Plane) (x : ProjectivePoint V) : Prop :=
  ∃ A : Frame, rowSpace (A * B) = p.space ∧ Full (toComplex A) ∧ x.conditions = homogeneousAt (toComplex A)

theorem matched_plane {p q : Plane} {x : ProjectivePoint V}
    (hp : Matches B p x) (hq : Matches B q x) : p = q := by
  obtain ⟨A,ha,hA,he⟩ := hp
  obtain ⟨D,hd,hD,hf⟩ := hq
  apply Plane.ext
  rw [← ha, ← hd]
  exact rowSpace_mul_right ((same_plane_iff hA hD).mpr (he.symm.trans hf)) _

theorem matched_point (hB : B.det ≠ 0) {p : Plane} {x y : ProjectivePoint V}
    (hx : Matches B p x) (hy : Matches B p y) : x = y := by
  obtain ⟨A,ha,hA,he⟩ := hx
  obtain ⟨D,hd,hD,hf⟩ := hy
  have hh := rowSpace_mul_right (ha.trans hd.symm) B⁻¹
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB),
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB)] at hh
  have heq := he.trans (((same_plane_iff hA hD).mp hh).trans hf.symm)
  cases x
  cases y
  simp only [ProjectivePoint.mk.injEq] at *
  exact heq

theorem real_equiv (hB : B.det ≠ 0) (hc : projClosure V = V) :
    Nonempty ((realPart B V) ≃ {x : ProjectivePoint V // x.IsReal}) := by
  have forward (p : realPart B V) : ∃ x : {x : ProjectivePoint V // x.IsReal}, Matches B p.val x.val := by
    obtain ⟨A,ha,hm,hf,hr⟩ := realPart_full hB p.property
    let x : ProjectivePoint V := ⟨homogeneousAt (toComplex A), toComplex A, hm, hf, rfl⟩
    exact ⟨⟨x, toComplex A, hm, hf, hr, rfl⟩, A, ha, hf, rfl⟩
  choose f hf using forward
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro p q he
    have hp := hf p
    rw [he] at hp
    exact Subtype.ext (matched_plane hp (hf q))
  · intro x
    obtain ⟨Y,hy,hr,hh,he⟩ := x.property
    obtain ⟨p,hp,A,ha,hx⟩ := all_real_points hc hB hy hr hh
    have hfull : Full (toComplex A) := by
      have hm := p.dimension
      rw [← ha,rowSpace,Matrix.finrank_span_range_row,
        Matrix.rank_mul_eq_left_of_det_ne_zero B A hB] at hm
      obtain ⟨i,-,hi⟩ := (rank_iff_ordered_minor A).mp hm
      exact (full_iff_pivot A).mpr ⟨i,hi⟩
    exact ⟨⟨p,hp⟩, Subtype.ext (matched_point hB (hf ⟨p,hp⟩) ⟨A,ha,hfull,he.trans hx⟩)⟩

end ProjectivePoint
end Boundary.Pivot.Plucker
