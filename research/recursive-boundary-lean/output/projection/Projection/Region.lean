import Projection.Ordered
import Projection.Continuous
import Projection.Lift
import Boundary.Interior

/-!
# The initial pair does satisfy all the unoriented region conditions

This is a positive assertion for every positive matrix at the offending
size, before imposing the recursive rule. The only atlas here is topological.
No assertion about orientation, forms or residues is made.
-/

noncomputable section

namespace Boundary.ABL

open Set Topology Boundary.Affine Pivot Pivot.Plucker FourStep

attribute [local irreducible] Matrix.det Matrix.inv Positive normalized
set_option maxRecDepth 4096

theorem real_grass : real grass = univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨Y,rfl⟩ := plane_surjective p
  exact ⟨Y.val,by rw [Matrix.mul_one];rfl,Set.mem_univ _⟩

theorem relative_univ (T : Set Plane) : ri univ T = interior T := by
  ext x
  change (x ∈ (univ : Set Plane) ∧ T ∈ 𝓝[univ] x) ↔ _
  rw [nhdsWithin_univ,mem_interior_iff_mem_nhds,and_iff_right (mem_univ _)]

theorem inside_grass (T : Set Plane) : inside (real grass) T = interior T := by
  rw [inside_eq,real_grass,relative_univ]

theorem tree_nonempty {Z : Data} (hz : Positive Z) : (tree Z).Nonempty := by
  let W := physicalWindow hz
  have h := physical_orthant hz
  have hn : nonnegOn walls W.base :=
    fun i hi => (h.corner i hi).ge
  have hs : W.e W.base ∈ region (normalized Z) :=
    (h.model W.base W.at_base hn).self_of_nhds.mpr hn
  rw [← (init_trace hz).trace] at hs
  exact ⟨_,hs⟩

theorem tree_dense_interior {Z : Data} (hz : Positive Z) :
    closure (interior (tree Z)) = tree Z := by
  refine Set.Subset.antisymm (closure_minimal interior_subset (tree_closed hz)) ?_
  rw [tree_eq]
  exact image_subset_closure_interior hz

theorem tree_region {Z : Data} (hz : Positive Z) : Region 16 grass (tree Z) := by
  refine ⟨grass_dimension,tree_nonempty hz,?_,tree_closed hz,Projection.tree_signs hz,?_,?_⟩
  · rw [real_grass]
    exact subset_univ _
  · rw [regularize_eq,real_grass,relative_univ,univ_inter,tree_dense_interior hz]
  · rw [inside_grass]
    exact open_atlas isOpen_interior

end Boundary.ABL
