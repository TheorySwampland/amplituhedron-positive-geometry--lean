import Projection.Grass.Space

/-!
# The compact nonnegative Grassmannian in arbitrary positive rank

Membership is intrinsic to the subspace. All ordered maximal minors of
any one frame have the same weak sign. In the negative case multiply the
first row by minus one. No assumption of total nonnegativity is made.
-/

noncomputable section

namespace Boundary.Projective

open Set Matrix Topology TauCeti TauCeti.finiteGrassmannian

attribute [local irreducible] Matrix.det Matrix.inv

variable {k n : ℕ}

def positivePart (k n : ℕ) : Set (finiteGrassmannian ℝ k n) :=
  {W | ∃ C : Mat k n ℝ, Nonnegative C ∧ spanRows C = W.val}

def forgetPart (k n : ℕ) : positivePart k n ≃ NonnegativePlane k n where
  toFun W := ⟨W.val.val,W.val.property,W.property⟩
  invFun W := ⟨⟨W.val,W.property.1⟩,W.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem subspace_le {A B : Mat k n ℝ} :
    spanRows A ≤ spanRows B ↔ ∃ U : Mat k k ℝ, U * B = A := by
  rw [spanRows,spanRows,Submodule.span_le,← range_vecMulLinear]
  constructor
  · intro h
    choose u hu using (fun i => show ∃ v, B.vecMulLinear v = A.row i from h ⟨i,rfl⟩)
    exact ⟨Matrix.of u,by ext i j; exact congrFun (hu i) j⟩
  · rintro ⟨U,rfl⟩ _ ⟨i,rfl⟩
    exact ⟨U.row i,rfl⟩

theorem subspace_mul (A : Mat k n ℝ) {U : Mat k k ℝ} (hu : U.det ≠ 0) :
    spanRows (U * A) = spanRows A :=
  le_antisymm (subspace_le.mpr ⟨_,rfl⟩)
    (subspace_le.mpr ⟨U⁻¹,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu)⟩)

def flipFirst (hk : 1 ≤ k) : Mat k k ℝ :=
  diagonal fun i => if i = ⟨0,hk⟩ then -1 else 1

theorem flipFirst_det (hk : 1 ≤ k) : (flipFirst hk).det = -1 := by
  simp [flipFirst,det_diagonal]

theorem representative_sign (hk : 1 ≤ k) (A : Mat k n ℝ) :
    (∃ C : Mat k n ℝ, Nonnegative C ∧ spanRows C = spanRows A) ↔
      Nonnegative A ∨ Nonnegative (flipFirst hk * A) := by
  constructor
  · rintro ⟨C,hc,he⟩
    obtain ⟨U,hu⟩ := subspace_le.mp he.ge
    have hd (s : Fin k → Fin n) :
        (A.submatrix id s).det = U.det * (C.submatrix id s).det := by
      rw [← hu]
      exact Matrix.det_mul U (C.submatrix id s)
    rcases le_total 0 U.det with hp|hn
    · exact Or.inl fun s hs => (hd s).symm ▸ mul_nonneg hp (hc s hs)
    · right
      intro s hs
      change 0 ≤ (flipFirst hk * A.submatrix id s).det
      rw [Matrix.det_mul,flipFirst_det,neg_one_mul,hd]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hn (hc s hs))
  · rintro (h|h)
    · exact ⟨A,h,rfl⟩
    · exact ⟨_,h,subspace_mul A (by rw [flipFirst_det];exact neg_ne_zero.mpr one_ne_zero)⟩

theorem frame_closed (k n : ℕ) : IsClosed {A : Mat k n ℝ | Nonnegative A} := by
  unfold Nonnegative
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_id.matrix_submatrix id s).matrix_det

theorem positivePart_closed (hk : 1 ≤ k) (n : ℕ) : IsClosed (positivePart k n) := by
  apply (isQuotientMap_iff_isClosed.mp isQuotientMap_frameSpan).2 (positivePart k n) |>.mpr
  let F := fun x : finiteFullRankFrame ℝ k n => Matrix.of x.val
  have hf : Continuous F := continuous_subtypeVal
  have he : frameSpan ⁻¹' positivePart k n =
      F ⁻¹' {A | Nonnegative A} ∪ (fun x => flipFirst hk * F x) ⁻¹' {A | Nonnegative A} :=
    Set.ext fun x => representative_sign hk (F x)
  rw [he]
  exact ((frame_closed k n).preimage hf).union
    ((frame_closed k n).preimage (continuous_const.matrix_mul hf))

theorem positivePart_compact (hk : 1 ≤ k) (n : ℕ) : IsCompact (positivePart k n) :=
  (positivePart_closed hk n).isCompact

end Boundary.Projective
