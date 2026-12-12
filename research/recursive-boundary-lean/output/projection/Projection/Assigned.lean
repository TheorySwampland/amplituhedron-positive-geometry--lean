import Projection.Descendant
import Projection.Chain

/-!
# The actual boundary assignments and their real geometry

The child is selected by the whole boundary. In addition to the component
and its exact A.1 region we keep its real equations and its nonempty patch.
No condition on an atlas at the remaining real interior points is imposed.
-/

noncomputable section

namespace Boundary.ABL

open Set Topology Boundary.Affine Pivot Pivot.Plucker FourStep

attribute [local irreducible] Matrix.det Matrix.inv Positive normalized
set_option maxRecDepth 4096

variable {n : ℕ} {X Y : Cone} {S T : Set Plane} {W : Window Idx}

structure Assigned (n : ℕ) (X : Cone) (S : Set Plane) (Y : Cone) (T : Set Plane) : Prop
    extends Step n X S Y T where
  parent : Stable X S
  parent_dim : topologicalKrullDim (ProjectivePoint X.val) = ↑(n + 1)
  stable : Stable Y T
  shape : RealFace n Y T

theorem Assigned.strict (h : Assigned n X S Y T) : Y.val ⊂ X.val := by
  refine ⟨h.component.1.trans h.parent.algebraic_subset,fun hs => ?_⟩
  have he := Subset.antisymm hs (h.component.1.trans h.parent.algebraic_subset)
  have hd := h.parent_dim
  rw [he,h.shape.dimension] at hd
  exact (Nat.ne_of_lt (Nat.lt_succ_self n)) (by exact_mod_cast hd)

theorem Assigned.included (h : Assigned n X S Y T) : T ⊆ boundarySet X S := by
  rw [h.part]
  exact h.parent.included Y

theorem Assigned.approach (h : Assigned n X S Y T) :
    T ⊆ closure (inside (real X) S) ∩ closure (real X \ S) := by
  rw [← h.parent.two_sided]
  exact h.included

theorem Assigned.proper (h : Assigned n X S Y T) : T ⊂ S := by
  refine ⟨fun _ hp => (h.included hp).1,fun hst => ?_⟩
  obtain ⟨p,hp⟩ := h.shape.patch.nonempty.mono (inside_subset _ _)
  have hb := h.included hp
  have hc : S ⊆ closure (∅ : Set Plane) := by
    refine h.parent.dense.trans (closure_mono ?_)
    exact fun _ hi => ((h.included (hst (inside_subset _ _ hi))).2 hi).elim
  simpa only [closure_empty,notMem_empty] using hc hb.1

theorem Assigned.signs (h : Assigned n X S Y T) : OrderedSigns T :=
  signs_of_representatives h.stable.semi

theorem Assigned.region_iff (h : Assigned n X S Y T) :
    Region n Y T ↔ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (inside (real Y) T)) :=
  h.stable.region_iff h.shape

theorem ChartTrace.global_dimension {B : Mat 8 8 ℝ} {hB : B.det ≠ 0}
    {P : Variety Idx} {D : Set Coord} (h : ChartTrace B hB n X S P D) :
    topologicalKrullDim (ProjectivePoint X.val) = n := by
  obtain ⟨V,hv,hX⟩ := h.geometry
  rw [hX,move_dimension,ProjectivePoint.dimension_cone,hv.height,WithBot.coe_natCast]

theorem ChartTrace.assign {B : Mat 8 8 ℝ} {hB : B.det ≠ 0}
    {P : Variety Idx} {D R : Set Coord} {J : Finset Idx}
    (h : ChartTrace B hB (n+1) X S P D) (hs : Stable X S)
    (ho : Orthant W walls R) (c : Component P D (W.face J))
    (hf : Follows W walls R J (W.face J) (induced P D (W.face J))) :
    ∃ Y, Assigned n X S Y (boundaryPiece X S Y) ∧
      ChartTrace B hB n Y (boundaryPiece X S Y) (W.face J) (induced P D (W.face J)) := by
  obtain ⟨Y,hc,hd⟩ := h.descend c
  have hr := hd.real_face ho hf
  exact ⟨Y,⟨⟨hc,rfl⟩,hs,h.global_dimension,hs.next hr.real_equations,hr⟩,hd⟩

theorem empty_face (W : Window Idx) : W.face ∅ = ambient Idx := by
  have h : ambient Idx ≤ W.face ∅ := bot_le
  by_contra hn
  have hlt : dim (W.face ∅) < ((16 : ℕ) : ℕ∞) :=
    Order.coheight_le_coe_iff.mp (show dim (ambient Idx) ≤ ((16 : ℕ) : ℕ∞) from
      by rw [ambient_dim];norm_num) _ (lt_of_le_of_ne h (Ne.symm hn))
  rw [Window.dim_exact] at hlt
  norm_num [Idx,Fintype.card_prod] at hlt

theorem tree_real_face {Z : Data} (hz : Positive Z) : RealFace 16 grass (tree Z) := by
  have h := init_trace hz
  have ho := physical_orthant hz
  have ht := ho.initial
  rw [← empty_face (physicalWindow hz)] at ht h
  exact h.real_face ho ht

end Boundary.ABL
