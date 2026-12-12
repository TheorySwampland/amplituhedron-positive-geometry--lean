import Projection.RegionSigns
import Projection.Region
import Projection.Closure

/-!
# Real properties inherited along the chain

Propagate closedness, finite homogeneous signs and regularization on the
whole Grassmannian. Identify the two-sided boundary and the precise remaining
condition for an assigned real face to pass the unoriented region test.
-/

noncomputable section

namespace Boundary.ABL

open Set Filter Topology TauCeti Boundary.Affine Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv Positive
set_option maxRecDepth 4096

variable {n : ℕ} {X Y : Cone} {S T : Set Plane}

structure Stable (X : Cone) (S : Set Plane) : Prop where
  equations : DefinedOverReal X.val
  subset : S ⊆ real X
  closed : IsClosed S
  semi : IsSemialgebraic (representatives S)
  regular : regularize (real X) S = S

theorem tree_stable {Z : Data} (hz : Positive Z) : Stable grass (tree Z) := by
  have h := tree_region hz
  exact ⟨⟨∅,by simp,by simp [grass]⟩,h.subset,h.closed,tree_semialgebraic hz,h.closure_interior⟩

theorem inside_subset (A D : Set Plane) : inside A D ⊆ D := by
  rw [inside_eq]
  exact fun _ hx => mem_of_mem_nhdsWithin hx.1 hx.2

theorem Stable.dense (h : Stable X S) : S ⊆ closure (inside (real X) S) := by
  nth_rw 1 [← h.regular]
  rw [regularize_eq,inside_eq]
  exact inter_subset_right

theorem Stable.boundary (h : Stable X S) :
    boundarySet X S = S ∩ closure (real X \ S) := by
  rw [boundarySet,inside_eq,relative_complement]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨hx,Classical.byContradiction fun he => hn ⟨h.subset hx,fun ht => he ht.2⟩⟩
  · exact fun hx => ⟨hx.1,fun ht => ht.2 ⟨ht.1,hx.2⟩⟩

theorem Stable.two_sided (h : Stable X S) :
    boundarySet X S = closure (inside (real X) S) ∩ closure (real X \ S) := by
  have he := Set.Subset.antisymm (closure_minimal (inside_subset _ _) h.closed) h.dense
  rw [h.boundary,he]

theorem Stable.boundary_closed (h : Stable X S) : IsClosed (boundarySet X S) := by
  rw [h.boundary]
  exact h.closed.inter isClosed_closure

theorem Stable.boundary_semi (h : Stable X S) :
    IsSemialgebraic (representatives (boundarySet X S)) := by
  rw [h.boundary,representatives_closed_in,representatives_sdiff]
  exact h.semi.inter ((real_semialgebraic h.equations).sdiff h.semi).closure

theorem Stable.algebraic_subset (h : Stable X S) : algebraicSet X S ⊆ X.val := by
  refine (projClosure_min ?_).trans X.property.1.le
  rintro _ ⟨A,⟨p,hp,he⟩,rfl⟩
  exact frame_mem _ _ (h.subset hp.1) he

theorem Stable.included (h : Stable X S) (Y : Cone) : boundaryPiece X S Y ⊆ boundarySet X S := by
  rw [boundaryPiece,regularize_eq,← inside_eq]
  exact inter_subset_right.trans (closure_minimal
    ((inside_subset _ _).trans inter_subset_right) h.boundary_closed)

theorem Stable.next (h : Stable X S) (hy : DefinedOverReal Y.val) :
    Stable Y (boundaryPiece X S Y) := by
  have hr := real_semialgebraic hy
  have hc : IsClosed (boundaryPiece X S Y) := by
    rw [boundaryPiece,regularize_eq]
    exact (real_closed hy).inter isClosed_closure
  have hi : boundaryPiece X S Y ⊆ real Y := by
    rw [boundaryPiece,regularize_eq]
    exact inter_subset_left
  refine ⟨hy,hi,hc,?_,?_⟩
  · rw [boundaryPiece,representatives_regularize,representatives_inter]
    exact hr.inter (semialgebraic_ri hr (hr.inter h.boundary_semi)).closure
  · rw [regularize_eq,← inside_eq]
    exact Set.Subset.antisymm
      (inter_subset_right.trans (closure_minimal (inside_subset _ _) hc))
      (subset_inter hi (regularize_dense _ _))

theorem Patch.nonempty (h : Patch S n) : S.Nonempty := by
  obtain ⟨_,_,_,_,⟨y,hy⟩,⟨e⟩⟩ := h
  exact ⟨_,(e.symm ⟨y,hy⟩).property.1⟩

theorem Stable.region_iff (h : Stable X S) (hf : RealFace n X S) :
    Region n X S ↔ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (inside (real X) S)) :=
  ⟨Region.atlas,fun ha => ⟨hf.dimension,hf.patch.nonempty.mono (inside_subset _ _),
    h.subset,h.closed,signs_of_representatives h.semi,h.regular,ha⟩⟩

end Boundary.ABL
