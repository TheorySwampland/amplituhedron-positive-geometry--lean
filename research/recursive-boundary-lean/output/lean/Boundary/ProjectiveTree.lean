import Boundary.ProjectiveA1
import Boundary.TreeMap

/-!
# The projected nonnegative Grassmannian in every admissible size

Use the alternating list of all maximal minors, including repeated and
permuted labels. This is a linear embedding of the ordinary Plücker
coordinates. The proof of totality applies before taking the image.
-/

noncomputable section

namespace Boundary.Projective

open Set Matrix

attribute [local irreducible] Matrix.det

variable {k n : ℕ} {K : Type} [Field K]

abbrev Labels (k : ℕ) := Fin k → Fin (k + 4)

def minors (A : Mat k (k + 4) K) : Labels k → K := fun s => (A.submatrix id s).det

theorem minors_ne_zero (A : Mat k (k + 4) K) : minors A ≠ 0 ↔ A.rank = k := by
  constructor
  · intro ha
    obtain ⟨s,hs⟩ := Function.ne_iff.mp ha
    have h := A.rank_submatrix_le id s
    rw [Matrix.rank_of_det_ne_zero (show (A.submatrix id s).det ≠ 0 from hs),Fintype.card_fin] at h
    exact le_antisymm (by simpa using A.rank_le_card_height) h
  · intro ha h
    obtain ⟨s,_,hs⟩ := (rank_iff_ordered_minor A).mp ha
    exact hs (congrFun h s)

def grass (k : ℕ) : Set (CLine (Labels k)) :=
  {x | ∃ A : Mat k (k + 4) ℂ, ∃ h : minors A ≠ 0, Projectivization.mk ℂ (minors A) h = x}

def tree (Z : Mat n (k + 4) ℝ) : Set (RLine (Labels k)) :=
  {x | ∃ C : Mat k n ℝ, Nonnegative C ∧ Module.finrank ℝ (spanRows C) = k ∧
    ∃ h : minors (C * Z) ≠ 0, Projectivization.mk ℝ (minors (C * Z)) h = x}

def RegionTest (k n : ℕ) (Z : Mat n (k + 4) ℝ) : Prop :=
  Recursive (4 * k) (grass k) (tree Z)

def AtlasTest (k n : ℕ) (Z : Mat n (k + 4) ℝ) : Prop :=
  Atlases (4 * k) (grass k) (tree Z)

theorem minors_ofReal (A : Mat k (k + 4) ℝ) :
    extend (minors A) = minors (A.map Complex.ofRealHom) :=
  funext fun i => Complex.ofRealHom.map_det_submatrix A id i

theorem tree_subset (Z : Mat n (k + 4) ℝ) : tree Z ⊆ real (grass k) := by
  rintro _ ⟨C,_,_,h,rfl⟩
  rw [real,mem_preimage,inclusion,Projectivization.map_mk]
  have hn := (show extend (minors (C * Z)) ≠ 0 from fun he => h (extend_injective (he.trans (map_zero _).symm)))
  rw [minors_ofReal] at hn
  exact ⟨_,hn,(Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,minors_ofReal]⟩⟩

variable {Z : Mat n (k + 4) ℝ}

theorem image_nonzero (hn : k + 4 ≤ n) (hz : Positive Z) {C : Mat k n ℝ}
    (hc : Nonnegative C) (hd : Module.finrank ℝ (spanRows C) = k) :
    minors (C * Z) ≠ 0 :=
  (minors_ne_zero _).mpr (product_full_rank (Nat.le_add_right _ _) hn
    ((sourceFrame_iff_finrank C).mpr ⟨hc,hd⟩) hz)

theorem image_independent {C D : Mat k n ℝ} (he : spanRows C = spanRows D)
    (hc : minors (C * Z) ≠ 0) (hd : minors (D * Z) ≠ 0) :
    Projectivization.mk ℝ (minors (C * Z)) hc =
      Projectivization.mk ℝ (minors (D * Z)) hd := by
  have hl := he.le
  rw [spanRows,spanRows,Submodule.span_le,← range_vecMulLinear] at hl
  choose u hu using (fun i => show ∃ v, D.vecMulLinear v = C.row i from hl ⟨i,rfl⟩)
  let U := Matrix.of u
  have hm : U * D = C := by ext i j;exact congrFun (hu i) j
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨U.det,?_⟩
  rw [← hm,Matrix.mul_assoc]
  exact funext fun s => (Matrix.det_mul U ((D * Z).submatrix id s)).symm

theorem exists_image (hn : k + 4 ≤ n) (hz : Positive Z) (W : NonnegativePlane k n) :
    ∃ x : RLine (Labels k), ∀ C : Mat k n ℝ, spanRows C = W.val →
      ∀ h : minors (C * Z) ≠ 0, Projectivization.mk ℝ (minors (C * Z)) h = x := by
  obtain ⟨D,hd,he⟩ := W.property.2
  have h := image_nonzero hn hz hd (by rw [he,W.property.1])
  exact ⟨Projectivization.mk ℝ _ h,fun _ hc hh => image_independent (hc.trans he.symm) hh h⟩

def mapPlane (hn : k + 4 ≤ n) (hz : Positive Z) (W : NonnegativePlane k n) :=
  (exists_image hn hz W).choose

theorem tree_range (hn : k + 4 ≤ n) (hz : Positive Z) : tree Z = Set.range (mapPlane hn hz) := by
  ext x
  constructor
  · rintro ⟨C,hc,hd,h,rfl⟩
    let W : NonnegativePlane k n := ⟨_,hd,C,hc,rfl⟩
    exact ⟨W,((exists_image hn hz W).choose_spec C rfl h).symm⟩
  · rintro ⟨W,rfl⟩
    obtain ⟨C,hc,he⟩ := W.property.2
    have hd : Module.finrank ℝ (spanRows C) = k := he.symm ▸ W.property.1
    exact ⟨C,hc,hd,_,(exists_image hn hz W).choose_spec C he (image_nonzero hn hz hc hd)⟩

end Boundary.Projective
