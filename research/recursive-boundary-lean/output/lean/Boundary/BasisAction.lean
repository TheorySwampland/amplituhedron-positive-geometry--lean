import Boundary.MinorAction
import Boundary.Global

/-!
# Changing projective coordinates preserves components and dimension

Use the action on frame representatives, with homogeneous equations
pulled back by Cauchy–Binet. This also transports components of reducible
algebraic boundaries.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Set ProjectivePoint

attribute [local irreducible] Matrix.det Matrix.inv

variable {B : BasisMatrix}

theorem inverse_regular (h : B.det ≠ 0) : B⁻¹.det ≠ 0 :=
  (B.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h)).ne_zero

theorem closed_move (h : B.det ≠ 0) {T : Set CFrame} (hc : projClosure T = T) :
    projClosure (move B T) = move B T := by
  rw [← move_closure h,hc]

def moveCone (h : B.det ≠ 0) (W : Cone) : Cone :=
  ⟨move B W.val,closed_move h W.property.1,W.property.2.move h⟩

def coneAction (h : B.det ≠ 0) : Cone ≃o Cone where
  toFun := moveCone h
  invFun := moveCone (inverse_regular h)
  left_inv := fun W => Subtype.ext (move_cancel h W.val)
  right_inv := fun W => Subtype.ext (move_cancel' h W.val)
  map_rel_iff' := by
    intro V W
    change move B V.val ⊆ move B W.val ↔ V.val ⊆ W.val
    refine ⟨?_,fun h => move_mono B h⟩
    intro hm
    have hh := move_mono B⁻¹ hm
    rwa [move_cancel h,move_cancel h] at hh

theorem move_grass (h : B.det ≠ 0) : moveCone h grass = grass := by
  apply Subtype.ext
  change move B univ = univ
  exact eq_univ_of_forall fun Y =>
    ⟨Y * B⁻¹,mem_univ _,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)⟩

theorem move_dimension (h : B.det ≠ 0) (W : Cone) :
    topologicalKrullDim (ProjectivePoint (moveCone h W).val) =
      topologicalKrullDim (ProjectivePoint W.val) := by
  rw [dimension_cone,dimension_cone]
  exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (Order.height_orderIso (coneAction h) W)

theorem maximal_of_point_component {W : Cone} {V : Set CFrame}
    (hc : IsProjectiveComponent W.val V) : MaximalComponent W.val V := by
  refine ⟨W.property.1,W.property.2,hc.2.1,?_⟩
  intro T ht hi hwt htv
  let U : Cone := ⟨T,ht,hi⟩
  have hs : points V W.val ⊆ points V U.val := by
    rintro x ⟨Y,hy,hr,he⟩
    exact ⟨Y,hwt hy,hr,he⟩
  have hrev := hc.2.2.2 (irreducible_points U htv) hs
  change U.val ⊆ W.val
  rw [← recover_frames U htv,← recover_frames W hc.2.1]
  apply projClosure_min
  rintro Y ⟨hy,hr,x,hx,he⟩
  exact ⟨hy,hr,x,hrev hx,he⟩

theorem MaximalComponent.move_by {W : Cone} {V : Set CFrame} (hc : MaximalComponent W.val V)
    (h : B.det ≠ 0) : MaximalComponent (moveCone h W).val (move B V) := by
  refine ⟨(moveCone h W).property.1,(moveCone h W).property.2,move_mono B hc.subset,?_⟩
  intro T ht hi hwt htv
  have ha : W.val ⊆ move B⁻¹ T := by
    have hm := move_mono B⁻¹ (show move B W.val ⊆ T from hwt)
    rwa [move_cancel h] at hm
  have hb : move B⁻¹ T ⊆ V := by
    have hm := move_mono B⁻¹ htv
    rwa [move_cancel h] at hm
  have hm := move_mono B <| hc.maximal _ (closed_move (inverse_regular h) ht)
    (hi.move (inverse_regular h)) ha hb
  rw [move_cancel' h] at hm
  exact hm

theorem move_component {W : Cone} {V : Set CFrame}
    (hc : IsProjectiveComponent W.val V) (hV : projClosure V = V) (h : B.det ≠ 0) :
    IsProjectiveComponent (moveCone h W).val (move B V) := by
  have ht := (maximal_of_point_component hc).move_by h
  exact ⟨ht.closed,ht.subset,ht.mem_components (closed_move h hV)⟩

end Boundary.Pivot.Plucker
