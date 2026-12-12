import Projection.Operations
import Projection.PointGeometry

/-!
# What passes to every boundary pair before checking manifolds or forms

Start with the algebraic and real data of the parent in A.1. The assigned
child inherits all fields of this predicate with the normality condition
omitted. Its real interior generates the component even if the parent has
no atlas. Each child point is approached from both sides in the parent.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology Canonical

variable {ι : Type}
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

variable {X Y : Set (CLine ι)} {S : Set (RLine ι)}

theorem inside_regularize (X : Set (CLine ι)) (S : Set (RLine ι)) :
    inside X S ⊆ inside X (regularize X S) := by
  unfold inside regularize
  apply image_mono
  rw [Set.preimage_image_eq _ Subtype.val_injective]
  exact isOpen_interior.subset_interior_iff.mpr subset_closure

theorem regularize_idem (X : Set (CLine ι)) (S : Set (RLine ι)) :
    regularize X (regularize X S) = regularize X S := by
  conv_lhs => rw [regularize_eq]
  have hs : inside X (regularize X S) ⊆ closure (inside X S) :=
    (inside_sub _ _).trans (by rw [regularize_eq];exact inter_subset_right)
  conv_rhs => rw [regularize_eq]
  exact Subset.antisymm
    (inter_subset_inter Subset.rfl (closure_minimal hs isClosed_closure))
    (inter_subset_inter Subset.rfl (closure_mono (inside_regularize _ _)))

theorem regularize_closed (hx : definedOverReal X) (S : Set (RLine ι)) :
    IsClosed (regularize X S) := by
  rw [regularize_eq]
  exact hx.closed_real.inter isClosed_closure

theorem inside_of_closed (hs : IsClosed S) (hd : regularize X S = S) :
    closure (inside X S) = S := by
  refine Subset.antisymm (closure_minimal (inside_sub _ _) hs) ?_
  exact hd.ge.trans (by rw [regularize_eq]; exact inter_subset_right)

theorem boundary_closures (hs : IsClosed S) (hx : S ⊆ real X) (hd : regularize X S = S) :
    boundary X S = closure (inside X S) ∩ closure (real X \ S) := by
  rw [inside_of_closed hs hd,boundary,inside_eq,ABL.relative_complement]
  ext x
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,Classical.byContradiction fun he => hn ⟨hx h,fun ht => he ht.2⟩⟩
  · exact fun h => ⟨h.1,fun ht => ht.2 ⟨ht.1,h.2⟩⟩

theorem piece_subset (hs : IsClosed S) (hx : S ⊆ real X) (hd : regularize X S = S) :
    piece X S Y ⊆ boundary X S := by
  have hc : IsClosed (boundary X S) := by
    rw [boundary_closures hs hx hd]
    exact isClosed_closure.inter isClosed_closure
  rw [piece,regularize_eq]
  exact inter_subset_right.trans (closure_minimal ((inside_sub _ _).trans inter_subset_right) hc)

variable [Fintype ι] {n m : ℕ} {normal : Bool}

omit [Fintype ι] in
theorem divisor.subset (h : divisor X S Y n) (hg : Geometry normal m X S) : Y ⊆ X :=
  h.1.trans (closure_minimal (by
    rintro _ ⟨x,hx,rfl⟩
    exact hg.subset hx.1) (closed_of_real_equations hg.equations))

theorem divisor.generated (h : divisor X S Y n) (hg : Geometry normal m X S) :
    closure (inclusion '' inside Y (piece X S Y)) = Y := by
  refine Subset.antisymm (closure_minimal ?_ h.closed) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact inside_real _ _ hx
  · exact (h.real_interior (hg.semialgebraic.boundary hg.equations)).ge.trans
      (closure_mono (image_mono (inside_regularize _ _)))

theorem divisor.nonempty (h : divisor X S Y n) (hg : Geometry normal m X S) :
    (inside Y (piece X S Y)).Nonempty := by
  have he := h.irreducible.nonempty
  nth_rw 1 [← h.generated hg] at he
  exact (closure_nonempty_iff.mp he).of_image

omit [Fintype ι] in
theorem piece_approach (Y : Set (CLine ι)) (hg : Geometry normal m X S) :
    piece X S Y ⊆ closure (inside X S) ∩ closure (real X \ S) := by
  rw [← boundary_closures hg.closed hg.subset hg.dense]
  exact piece_subset hg.closed hg.subset hg.dense

theorem divisor.inherit (h : divisor X S Y n) (hg : Geometry normal m X S) :
    Geometry false n Y (piece X S Y) := by
  refine ⟨h.equations,h.irreducible,h.2.2,(h.nonempty hg).mono (inside_sub _ _),?_,
    regularize_closed h.equations _,hg.semialgebraic.piece hg.equations h,
    regularize_idem _ _,by simp⟩
  rw [piece,regularize_eq]
  exact inter_subset_left

end Boundary.Projective
