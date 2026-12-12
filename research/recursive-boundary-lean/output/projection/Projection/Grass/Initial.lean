import Projection.Grass.Dense
import Projection.Grass.Assertion
import Projection.Face

/-!
# The starting pair in every admissible size

The initial unsigned region and the ordinary normality predicate hold
for every positive input. Initial conditions can thus be separated exactly
from the recursive manifold obstruction. Neither a form nor a choice of
orientation is needed for this conclusion.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology Canonical

attribute [local irreducible] Matrix.det Matrix.inv

theorem patch_of_atlas {α : Type} [TopologicalSpace α] {S : Set α} {d : ℕ}
    (hn : S.Nonempty) (ha : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) S)) :
    Patch S d := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨h⟩ := Affine.atlas_of_euclidean ha
  let y : S := ⟨x,hx⟩
  let e := chartAt (Fin d → ℝ) y
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp e.open_source
  have hs : (Subtype.val : S → α) '' e.source = S ∩ U := by
    rw [← he,image_preimage_eq_range_inter,Subtype.range_val]
  let g := (IsEmbedding.subtypeVal.homeomorphImage e.source).trans (Homeomorph.setCongr hs)
  exact ⟨U,ho,e.target,e.open_target,⟨e y,e.map_source (mem_chart_source _ _)⟩,
    ⟨g.symm.trans e.toHomeomorphSourceTarget⟩⟩

variable {k n : ℕ} {Z : Mat n (k+4) ℝ}
local instance initialZariski {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

theorem initial_geometry (normal : Bool) (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    Geometry normal (4*k) (grass k) (tree Z) := by
  refine ⟨grass_defined hk,grass_irreducible k,?_,
    (tree_interior_nonempty hk hn hp).mono (inside_sub _ _),
    tree_subset _,tree_closed hk hn hp,tree_signs _,tree_regular hk hn hp,
    fun _ => Chart.normal k⟩
  rw [Chart.grass_dimension]
  norm_num

theorem initial_region (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    Region (4*k) (grass k) (tree Z) :=
  (region_iff (initial_geometry true hk hn hp)).mpr (Chart.atlas_inside hk _)

theorem initial_face (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    Face (4*k) (grass k) (tree Z) :=
  ⟨initial_geometry false hk hn hp,Chart.generated hk (tree_interior_nonempty hk hn hp),
    patch_of_atlas (tree_interior_nonempty hk hn hp) (initial_region hk hn hp).charts⟩

theorem initial_properties (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    Canonical.Normal (grass k) ∧ Face (4*k) (grass k) (tree Z) ∧
      Region (4*k) (grass k) (tree Z) ∧
      (Recursive (4*k) (grass k) (tree Z) ↔ Atlases (4*k) (grass k) (tree Z)) :=
  ⟨Chart.normal _,initial_face hk hn hp,initial_region hk hn hp,
    recursive_iff (initial_geometry true hk hn hp)⟩

theorem initial_subspaces (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    let X := Set.range (pluckerPoint (K := ℂ) (k := k))
    let S := pluckerPoint '' Set.range (project hn hp)
    Canonical.Normal X ∧ Region (4*k) X S ∧ closure (Projective.inclusion '' inside X S) = X ∧
      Patch (inside X S) (4*k) ∧ (Recursive (4*k) X S ↔ Atlases (4*k) X S) := by
  dsimp only
  rw [complex_grass,projected_set]
  obtain ⟨hn',f,r,hr⟩ := initial_properties hk hn hp
  exact ⟨hn',r,f.generated,f.patch,hr⟩

theorem every_initial : ∀ k n : ℕ, 1 ≤ k → k+4 ≤ n →
    ∀ Z : Mat n (k+4) ℝ, (∀ s : Fin (k+4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) →
      Canonical.Normal (grass k) ∧ Region (4*k) (grass k) (tree Z) :=
  fun _ _ hk hn _ hp => ⟨Chart.normal _,initial_region hk hn hp⟩

theorem unsigned_iff_atlases : EverySize RegionTest ↔ EverySize AtlasTest := by
  constructor
  · intro h k n hk hn
    obtain ⟨U,hu,hu',hg⟩ := h k n hk hn
    exact ⟨U,hu,hu',fun Z hz hp => (hg Z hz hp).atlases⟩
  · intro h k n hk hn
    obtain ⟨U,hu,hu',hg⟩ := h k n hk hn
    exact ⟨U,hu,hu',fun Z hz hp => (initial_properties hk hn hp).2.2.2.mpr (hg Z hz hp)⟩

end Boundary.Projective
