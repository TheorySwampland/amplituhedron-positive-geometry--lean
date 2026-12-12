import Boundary.BasisAction

/-!
# Moving the entire recursion back to the original basis

The sets of real planes stay in the original coordinates. A frame in
basis B represents the same plane as its product with B in the identity
basis. The homogeneous algebraic boundary changes by the corresponding
complex action, with the real subsets unchanged.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix Set

attribute [local irreducible] Matrix.det Matrix.inv Positive
set_option maxRecDepth 4096

variable {B : Mat 8 8 ℝ}

def complexBasis (B : Mat 8 8 ℝ) : BasisMatrix := B.map Complex.ofRealHom

theorem complexBasis_det (h : B.det ≠ 0) : (complexBasis B).det ≠ 0 :=
  fun he => Complex.ofReal_ne_zero.mpr h ((Complex.ofRealHom.map_det B).trans he)

theorem complex_product (Y : Frame) (B : Mat 8 8 ℝ) :
    toComplex (Y * B) = toComplex Y * complexBasis B := Matrix.map_mul

theorem realPart_change (h : B.det ≠ 0) (V : Set CFrame) :
    realPart 1 (move (complexBasis B) V) = realPart B V := by
  ext p
  constructor
  · rintro ⟨Y,hy,X,hx,he⟩
    rw [Matrix.mul_one] at hy
    refine ⟨Y * B⁻¹, ?_, ?_⟩
    · rwa [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)]
    have hh : toComplex (Y * B⁻¹) * complexBasis B = X * complexBasis B := by
      rw [← complex_product,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)]
      exact he.symm
    have hc := isUnit_iff_ne_zero.mpr (complexBasis_det h)
    have hm : toComplex (Y * B⁻¹) * complexBasis B * (complexBasis B)⁻¹ =
        X * complexBasis B * (complexBasis B)⁻¹ := congrArg (fun Z : CFrame => Z * (complexBasis B)⁻¹) hh
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ hc,
      Matrix.mul_nonsing_inv_cancel_right _ _ hc] at hm
    rwa [hm]
  · rintro ⟨Y,hy,hv⟩
    exact ⟨Y * B, by rwa [Matrix.mul_one], toComplex Y,hv,(complex_product Y B).symm⟩

theorem representatives_change (h : B.det ≠ 0) (S : Set Plane) :
    toComplex '' ambientFrames 1 S = move (complexBasis B) (toComplex '' ambientFrames B S) := by
  ext Z
  constructor
  · rintro ⟨Y,⟨p,hp,he⟩,rfl⟩
    rw [Matrix.mul_one] at he
    have eh := Matrix.nonsing_inv_mul_cancel_right B Y (isUnit_iff_ne_zero.mpr h)
    refine ⟨toComplex (Y * B⁻¹),⟨Y * B⁻¹,⟨p,hp,by rwa [eh]⟩,rfl⟩,?_⟩
    change toComplex (Y * B⁻¹) * complexBasis B = toComplex Y
    rw [← complex_product,eh]
  · rintro ⟨_,⟨Y,⟨p,hp,he⟩,rfl⟩,rfl⟩
    exact ⟨Y * B,⟨p,hp,by rwa [Matrix.mul_one]⟩,complex_product Y B⟩

theorem realBoundary_change (h : B.det ≠ 0) (V : Set CFrame) (S : Set Plane) :
    realBoundary 1 (move (complexBasis B) V) S = realBoundary B V S := by
  rw [realBoundary,realBoundary,realPart_change h]

theorem algebraicBoundary_change (h : B.det ≠ 0) (V : Set CFrame) (S : Set Plane) :
    algebraicBoundary 1 (move (complexBasis B) V) S =
      move (complexBasis B) (algebraicBoundary B V S) := by
  rw [algebraicBoundary,algebraicBoundary,realBoundary_change h,representatives_change h,
    move_closure (complexBasis_det h)]

theorem subregion_change (h : B.det ≠ 0) (V W : Set CFrame) (S : Set Plane) :
    subregion 1 (move (complexBasis B) V) S (move (complexBasis B) W) = subregion B V S W := by
  rw [subregion,realBoundary_change h,realPart_change h,subregion]

theorem RegionAt.change (h : B.det ≠ 0) {V : Set CFrame} {S : Set Plane} {n : ℕ}
    (hr : RegionAt 1 (move (complexBasis B) V) S n) : RegionAt B V S n := by
  obtain ⟨hsub,hclosed,hdense,hatlas,hsigns⟩ := hr
  rw [realPart_change h] at hsub hdense hatlas
  exact ⟨hsub,hclosed,hdense,hatlas,hsigns⟩

theorem DivisorAt.change (h : B.det ≠ 0) {V W : Cone} {S : Set Plane} {n : ℕ}
    (hd : DivisorAt B n V S W) :
    DivisorAt 1 n (moveCone (complexBasis_det h) V) S (moveCone (complexBasis_det h) W) := by
  refine ⟨?_,(move_dimension (complexBasis_det h) W).trans hd.2⟩
  change IsProjectiveComponent _ (algebraicBoundary 1 (move (complexBasis B) V.val) S)
  rw [algebraicBoundary_change h]
  exact move_component (W := W) hd.1 (projClosure_idem _) (complexBasis_det h)

theorem GlobalRequired.in_basis (h : B.det ≠ 0) {n : ℕ} {V : Cone} {S : Set Plane}
    (g : GlobalRequired 1 n (moveCone (complexBasis_det h) V) S) :
    GlobalRequired B n V S := by
  induction n generalizing V S with
  | zero => exact RegionAt.change h g
  | succ n ih =>
    refine ⟨g.1.change h, ?_⟩
    intro W hw
    have hs := g.2 _ (hw.change h)
    change GlobalRequired 1 n (moveCone (complexBasis_det h) W)
      (subregion 1 (move (complexBasis B) V.val) S (move (complexBasis B) W.val)) at hs
    rw [subregion_change h] at hs
    exact ih hs

/-- The original external matrix enters only through the row-space image. -/
def StandardTest (Z : Data) : Prop := GlobalRequired 1 16 grass (amplituhedron Z)

theorem StandardTest.toGlobal {Z : Data} (hZ : Positive Z) (g : StandardTest Z) :
    GlobalTest Z := by
  apply GlobalRequired.in_basis (headBlock_pos (n := 8) hZ).ne'
  rw [move_grass]
  exact g

end Boundary.Pivot.Plucker
