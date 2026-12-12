import Projection.Grass.Image
import Boundary.Smoothing

/-!
# The top-level real interior in every size

The map on full frames is open onto the real Grassmannian near each
strict source. Lift nearby target frames by a linear retraction. Gaussian
smoothing then approximates all images by points of this interior.
-/

noncomputable section

namespace Boundary.Projective

open Set Matrix Topology Filter TauCeti TauCeti.finiteGrassmannian Projectivization

attribute [local irreducible] Matrix.det Matrix.inv

variable {k n : ℕ} {Z : Mat n (k+4) ℝ}

theorem external_section (hn : k+4 ≤ n) (hp : Positive Z) :
    ∃ L : Mat (k+4) n ℝ, L * Z = 1 := by
  let f := Fin.castLE hn
  let L := (1 : Mat n n ℝ).submatrix f id
  have he : L * Z = Z.submatrix f id := Matrix.one_submatrix_mul f (Equiv.refl _) Z
  have hd := (hp f (fun _ _ h => h)).ne'
  exact ⟨(Z.submatrix f id)⁻¹ * L,by
    rw [Matrix.mul_assoc,he,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]⟩

theorem strict_exists (h : k ≤ n) : ∃ A : Mat k n ℝ, StrictFrame A := by
  refine ⟨(gaussianSmoothing n 1).submatrix (Fin.castLE h) id,fun s hs => ?_⟩
  exact gaussianSmoothing_minor_pos (by norm_num : (0 : ℝ) < 1)
    (show StrictMono (Fin.castLE h) from fun _ _ hij => hij) hs

theorem strict_in_range (hn : k+4 ≤ n) (hp : Positive Z)
    (Y : Rows ℝ k) {A : Mat k n ℝ} (ha : StrictFrame A) (he : A * Z = Matrix.of Y.val) :
    frameSpan Y ∈ Set.range (push hn hp) := by
  obtain ⟨h₁,h₂⟩ := (sourceFrame_iff_finrank A).mp (ha.source ((Nat.le_add_right k 4).trans hn))
  let W : positivePart k n := ⟨⟨spanRows A,h₂⟩,A,h₁,rfl⟩
  refine ⟨W,Subtype.ext ?_⟩
  rw [push_span hn hp W (A := A) rfl,he]
  rfl

theorem strict_interior (hn : k+4 ≤ n) (hp : Positive Z)
    {C : Mat k n ℝ} (hc : StrictFrame C) (hCZ : minors (C * Z) ≠ 0) :
    frameSpan (rowFrame (C * Z) hCZ) ∈ interior (Set.range (push hn hp)) := by
  obtain ⟨L,hL⟩ := external_section hn hp
  let A (Y : Rows ℝ k) := C + (Matrix.of Y.val - C * Z) * L
  have ha : Continuous A := continuous_const.add
    (((show Continuous (fun Y : Rows ℝ k => Matrix.of Y.val) from continuous_subtypeVal).sub
      continuous_const).matrix_mul continuous_const)
  have he (Y : Rows ℝ k) : A Y * Z = Matrix.of Y.val := by
    unfold A
    rw [Matrix.add_mul,Matrix.mul_assoc,hL,Matrix.mul_one,add_sub_cancel]
  have hs : frameSpan '' (A ⁻¹' {T | StrictFrame T}) ⊆ Set.range (push hn hp) := by
    rintro _ ⟨Y,hy,rfl⟩
    exact strict_in_range hn hp Y hy (he Y)
  refine interior_maximal hs (isOpenQuotientMap_frameSpan.isOpenMap _
    (strictFrame_open.preimage ha)) ⟨_,?_,rfl⟩
  change StrictFrame (C + (C * Z - C * Z) * L)
  rwa [sub_self,Matrix.zero_mul,add_zero]

theorem inside_encode (hk : 1 ≤ k) (D : Set (Gr ℝ k)) :
    inside (grass k) (encode '' D) = encode '' interior D := by
  have he : (Subtype.val : real (grass k) → RLine (Labels k)) ⁻¹' (encode '' D) =
      realHomeomorph hk '' D := by
    ext x
    exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,Subtype.ext h⟩,fun ⟨a,ha,h⟩ => ⟨a,ha,congrArg Subtype.val h⟩⟩
  rw [inside,he,← Homeomorph.image_interior,image_image]
  rfl

abbrev Sources (k n : ℕ) := {A : Mat k n ℝ // SourceFrame A}

def projected (hn : k+4 ≤ n) (hp : Positive Z) (A : Sources k n) : RLine (Labels k) :=
  mk ℝ (minors (A.val * Z)) ((minors_ne_zero _).mpr
    (product_full_rank (Nat.le_add_right _ _) hn A.property hp))

theorem projected_continuous (hn : k+4 ≤ n) (hp : Positive Z) :
    Continuous (projected hn hp) := by
  have h : Continuous fun A : Sources k n => A.val * Z :=
    continuous_subtypeVal.matrix_mul continuous_const
  exact continuous_mk (continuous_pi fun i => (h.matrix_submatrix id i).matrix_det) _

theorem projected_inside (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z)
    (A : Sources k n) (ha : StrictFrame A.val) :
    projected hn hp A ∈ inside (grass k) (tree Z) := by
  rw [image_range hn hp,inside_encode hk]
  have he : minors (A.val * Z) ≠ 0 := (minors_ne_zero _).mpr
    (product_full_rank (Nat.le_add_right _ _) hn A.property hp)
  exact ⟨_,strict_interior hn hp ha he,encode_matrix _ _⟩

theorem tree_interior_nonempty (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    (inside (grass k) (tree Z)).Nonempty := by
  have h := (Nat.le_add_right k 4).trans hn
  obtain ⟨A,hA⟩ := strict_exists h
  exact ⟨_,projected_inside hk hn hp ⟨A,hA.source h⟩ hA⟩

theorem tree_closure (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    closure (inside (grass k) (tree Z)) = tree Z := by
  refine Subset.antisymm (closure_minimal (inside_sub _ _) (tree_closed hk hn hp)) ?_
  rintro _ ⟨A,hA,hd,ha,rfl⟩
  let a : Sources k n := ⟨A,(sourceFrame_iff_finrank A).mpr ⟨hA,hd⟩⟩
  have ht : a ∈ closure {C : Sources k n | StrictFrame C.val} := by
    rw [closure_subtype]
    have hs : {T : Mat k n ℝ | StrictFrame T} ⊆
        (Subtype.val : Sources k n → _) '' {C | StrictFrame C.val} :=
      fun T h => ⟨⟨T,StrictFrame.source h ((Nat.le_add_right _ _).trans hn)⟩,h,rfl⟩
    exact closure_mono hs (strict_dense a.property)
  have hl : projected hn hp '' {C : Sources k n | StrictFrame C.val} ⊆
      inside (grass k) (tree Z) := by
    rintro _ ⟨C,hc,rfl⟩
    exact projected_inside hk hn hp C hc
  exact closure_mono hl (image_closure_subset_closure_image
    (projected_continuous hn hp) ⟨a,ht,rfl⟩)

theorem tree_regular (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    regularize (grass k) (tree Z) = tree Z := by
  rw [regularize_eq,tree_closure hk hn hp,inter_eq_self_of_subset_right (tree_subset Z)]

end Boundary.Projective
