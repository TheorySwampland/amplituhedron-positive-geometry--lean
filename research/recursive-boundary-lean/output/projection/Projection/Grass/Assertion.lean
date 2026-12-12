import Projection.Grass.Image
import Projection.Answer

/-!
# Statement on Mathlib's submodule Grassmannians

Both Grassmannians in the initial pair and the nonnegative source use
Module.Grassmannian. The target embedding is the upstream Plücker map
followed by an explicit split linear inclusion on the coordinates.
-/

noncomputable section

namespace Boundary.Projective

open Set TauCeti TauCeti.finiteGrassmannian Canonical

attribute [local irreducible] Matrix.det

variable {k n : ℕ} {Z : Mat n (k+4) ℝ}

def pluckerPoint {K : Type} [Field K] (W : GrMod K k) : Projectivization K (Labels k → K) :=
  encode ((moduleEquiv K k).symm W)

theorem pluckerPoint_injective {K : Type} [Field K] :
    Function.Injective (pluckerPoint (K := K) (k := k)) :=
  encode_injective.comp (moduleEquiv K k).symm.injective

theorem complex_grass (k : ℕ) :
    Set.range (pluckerPoint (K := ℂ) (k := k)) = grass k :=
  ((moduleEquiv ℂ k).symm.surjective.range_comp encode).trans (grass_eq_range k).symm

theorem real_grass (hk : 1 ≤ k) :
    Set.range (pluckerPoint (K := ℝ) (k := k)) = real (grass k) :=
  ((moduleEquiv ℝ k).symm.surjective.range_comp encode).trans (real_grass_eq hk).symm

abbrev SourceGrass (k n : ℕ) := Module.Grassmannian ℝ (Fin n → ℝ) (n-k)

def nonnegative (k n : ℕ) : Set (SourceGrass k n) :=
  {W | ∃ A : Mat k n ℝ, Nonnegative A ∧ spanRows A = W.toSubmodule}

def equivSource (hn : k+4 ≤ n) : positivePart k n ≃ nonnegative k n where
  toFun W := ⟨equivModuleGrassmannian ℝ (by omega : k ≤ n) W.val,W.property⟩
  invFun V := ⟨(equivModuleGrassmannian ℝ (by omega : k ≤ n)).symm V.val,V.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def project (hn : k+4 ≤ n) (hp : Positive Z) (W : nonnegative k n) : GrMod ℝ k :=
  moduleEquiv ℝ k (push hn hp ((equivSource hn).symm W))

theorem project_submodule (hn : k+4 ≤ n) (hp : Positive Z) (W : nonnegative k n) :
    (project hn hp W).toSubmodule = W.val.toSubmodule.map Z.vecMulLinear := rfl

theorem project_rows (hn : k+4 ≤ n) (hp : Positive Z) (W : nonnegative k n)
    {A : Mat k n ℝ} (h : spanRows A = W.val.toSubmodule) :
    (project hn hp W).toSubmodule = spanRows (A * Z) := by
  rw [project_submodule,← h,map_spanRows]

theorem projected_set (hn : k+4 ≤ n) (hp : Positive Z) :
    pluckerPoint '' Set.range (project hn hp) = tree Z := by
  rw [← range_comp, image_range hn hp,← range_comp]
  have h : pluckerPoint ∘ project hn hp =
      (encode ∘ push hn hp) ∘ (equivSource hn).symm := rfl
  rw [h,(equivSource hn).symm.surjective.range_comp]

theorem no_grassmannian_atlases :
    ¬ ∀ k n : ℕ, 1 ≤ k → ∀ hn : k+4 ≤ n,
      ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, ∀ hp : (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det),
          Atlases (4 * k) (Set.range (pluckerPoint (K := ℂ) (k := k)))
            (pluckerPoint '' Set.range (project (Z := Z) hn hp)) := by
  intro h
  apply no_atlases
  intro k n hk hn
  obtain ⟨U,hu,hne,hg⟩ := h k n hk hn
  refine ⟨U,hu,hne,fun Z hz hp => ?_⟩
  have ha := hg Z hz hp
  rw [complex_grass,projected_set] at ha
  exact ha

theorem no_grassmannian_family (normal : Bool) :
    ¬ ∀ k n : ℕ, 1 ≤ k → ∀ hn : k+4 ≤ n,
      ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, ∀ hp : (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det),
          PositiveGeometry normal (4 * k) (Set.range (pluckerPoint (K := ℂ) (k := k)))
            (pluckerPoint '' Set.range (project (Z := Z) hn hp)) := by
  intro h
  apply no_grassmannian_atlases
  intro k n hk hn
  obtain ⟨U,hu,hne,hg⟩ := h k n hk hn
  exact ⟨U,hu,hne,fun Z hz hp => (hg Z hz hp).recursive.atlases⟩

end Boundary.Projective
