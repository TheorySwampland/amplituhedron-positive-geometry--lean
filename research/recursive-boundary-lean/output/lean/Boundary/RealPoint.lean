import Boundary.FrameRank
import Boundary.HomogeneousPoint
import Boundary.ProjectiveReal

/-!
# Real projective points of the Grassmannian

Reality is tested by all ratios to a nonzero minor. The construction of
a real frame works for an arbitrary choice of the nonzero minor. It uses
no regularity assumption on a subvariety of the Grassmannian.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

set_option maxRecDepth 4096

open Matrix Set MvPolynomial

attribute [local irreducible] Matrix.det Matrix.inv

def RealRatios (Y : CFrame) : Prop :=
  ∀ I : Label, delta Y I ≠ 0 → ∀ J : Label, ∃ r : ℝ, delta Y J = (r : ℂ) * delta Y I

theorem delta_complex (Y : Frame) (I : Label) :
    delta (toComplex Y) I = Complex.ofReal (delta Y I) :=
  (Complex.ofRealHom.map_det_submatrix Y id I).symm

theorem real_ratios_frame (Y : Frame) : RealRatios (toComplex Y) := by
  intro I hi J
  rw [delta_complex] at hi
  refine ⟨delta Y J / delta Y I, ?_⟩
  rw [delta_complex, delta_complex, Complex.ofReal_div, div_mul_cancel₀ _ hi]

theorem delta_of_identity_block {K : Type} [CommRing K] {A : Mat 4 8 K} {I : Label} (h : A.submatrix id I = 1)
    (i : Fin 4) (j : Fin 8) :
    delta A (Function.update I i j) = A i j := by
  have he : A.submatrix id (Function.update I i j) =
      (1 : Mat 4 4 K).updateCol i (fun k => A k j) := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq, Function.update_apply, Matrix.updateCol_apply]
    by_cases hb : b = i
    · simp [hb]
    · simp only [ite_eq_right hb]
      exact congrArg (fun T : Mat 4 4 K => T a b) h
  rw [delta, he, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem real_factor {Y : CFrame} (hf : Full Y) (hr : RealRatios Y) :
    ∃ A : Frame, ∃ U : Mat 4 4 ℂ, U.det ≠ 0 ∧ Y = U * toComplex A ∧
      Module.finrank ℝ (rowSpace A) = 4 := by
  obtain ⟨I,hI⟩ := hf
  let U := Y.submatrix id I
  let N := U⁻¹ * Y
  have hd : U.det ≠ 0 := hI
  have hN : N.submatrix id I = 1 := by
    change U⁻¹ * U = 1
    exact Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hd)
  have he : Y = U * N :=
    (Matrix.mul_nonsing_inv_cancel_left U Y (isUnit_iff_ne_zero.mpr hd)).symm
  have hr' (i : Fin 4) (j : Fin 8) : ∃ r : ℝ, N i j = (r : ℂ) := by
    obtain ⟨r,h⟩ := hr I hI (Function.update I i j)
    refine ⟨r, mul_left_cancel₀ hd ?_⟩
    rw [← delta_of_identity_block hN]
    change (U.det • delta N) (Function.update I i j) = _
    rw [← delta_mul_left, ← he, h, mul_comm]
    rfl
  choose a ha using hr'
  let A := Matrix.of a
  have hn : toComplex A = N := by
    ext i j
    exact (ha i j).symm
  refine ⟨A,U,hd,by rw [hn, ← he], rowSpace_finrank_of_minor A I ?_⟩
  apply Complex.ofReal_ne_zero.mp
  change Complex.ofReal (delta A I) ≠ 0
  rw [← delta_complex, hn, delta, hN, Matrix.det_one]
  exact one_ne_zero

theorem real_representative {Y : CFrame} {V : Set CFrame}
    (hc : projClosure V = V) (hy : Y ∈ V) (hf : Full Y) (hr : RealRatios Y) :
    ∃ A : Frame, toComplex A ∈ V ∧ Module.finrank ℝ (rowSpace A) = 4 ∧
      homogeneousAt Y = homogeneousAt (toComplex A) := by
  obtain ⟨A,U,hd,he,hA⟩ := real_factor hf hr
  have hm : toComplex A ∈ V := by
    rw [← hc]
    intro d F hg hv
    have hz := hv Y hy
    rw [he, delta_mul_left, hg.eval_smul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero d hd)
  have hf' : Full (toComplex A) := by
    obtain ⟨I,hI⟩ := hf
    rw [he, delta_mul_left, Pi.smul_apply, smul_eq_mul] at hI
    exact ⟨I,(mul_ne_zero_iff.mp hI).2⟩
  exact ⟨A,hm,hA,(homogeneousAt_eq_iff hf').mpr ⟨U.det,hd,by rw [he,delta_mul_left]⟩⟩

theorem all_real_points {V : Set CFrame} (hc : projClosure V = V)
    {B : Mat 8 8 ℝ} (hB : B.det ≠ 0) {Y : CFrame} (hy : Y ∈ V)
    (hf : Full Y) (hr : RealRatios Y) :
    ∃ p ∈ realPart B V, ∃ A : Frame, rowSpace (A * B) = p.space ∧
      homogeneousAt Y = homogeneousAt (toComplex A) := by
  obtain ⟨A,ha,hrank,he⟩ := real_representative hc hy hf hr
  have h : Module.finrank ℝ (rowSpace (A * B)) = 4 := by
    rw [rowSpace, Matrix.finrank_span_range_row, Matrix.rank_mul_eq_left_of_det_ne_zero B A hB,
      ← Matrix.finrank_span_range_row]
    exact hrank
  exact ⟨⟨rowSpace (A * B),h⟩,⟨A,rfl,ha⟩,A,rfl,he⟩

theorem realPart_full {V : Set CFrame} {B : Mat 8 8 ℝ} (hB : B.det ≠ 0)
    {p : Plane} (hp : p ∈ realPart B V) :
    ∃ A : Frame, rowSpace (A * B) = p.space ∧ toComplex A ∈ V ∧
      Full (toComplex A) ∧ RealRatios (toComplex A) := by
  obtain ⟨A,he,ha⟩ := hp
  have h : A.rank = 4 := by
    have h := p.dimension
    rw [← he, rowSpace, Matrix.finrank_span_range_row,
      Matrix.rank_mul_eq_left_of_det_ne_zero B A hB] at h
    exact h
  obtain ⟨i,-,hi⟩ := (rank_iff_ordered_minor A).mp h
  refine ⟨A,he,ha,⟨i,?_⟩,real_ratios_frame A⟩
  rw [delta_complex]
  exact Complex.ofReal_ne_zero.mpr hi

end Boundary.Pivot.Plucker
