import Boundary.ConeDimension
import Boundary.HomogeneousPoint
import Mathlib.Topology.KrullDimension

/-!
# Dimension on the space of projective points

Passing to nonzero projective representatives identifies irreducible
homogeneous closed subsets with Mathlib's irreducible closed subsets of the
point space. The induced order isomorphism identifies the dimensions.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Set MvPolynomial TopologicalSpace

namespace ProjectivePoint

variable {V W : Set CFrame}

def includePoints (h : W ⊆ V) (x : ProjectivePoint W) : ProjectivePoint V where
  conditions := x.conditions
  represented := by
    obtain ⟨Y,hY,hr,he⟩ := x.represented
    exact ⟨Y,h hY,hr,he⟩

theorem ext_conditions {x y : ProjectivePoint V} (he : x.conditions = y.conditions) : x = y := by
  cases x
  cases y
  simp only [ProjectivePoint.mk.injEq]
  exact he

theorem continuous_include (h : W ⊆ V) : Continuous (includePoints h) := by
  apply continuous_def.mpr
  intro U hu x hx
  obtain ⟨d,F,hf,hxF,hs⟩ := hu (includePoints h x) hx
  exact ⟨d,F,hf,hxF,fun _ hy => hs hy⟩

theorem range_points (h : W ⊆ V) : includePoints h '' points W W = points V W := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · rintro ⟨Y,hY,hr,he⟩
    let y : ProjectivePoint W := ⟨homogeneousAt Y, Y,hY,hr,rfl⟩
    exact ⟨y,⟨Y,hY,hr,rfl⟩,ext_conditions he.symm⟩

theorem closed_points (W : Cone) : IsClosed (points V W.val) := by
  apply isOpen_compl_iff.mp
  intro x hx
  obtain ⟨Y,hY,hr,he⟩ := x.represented
  have hn : Y ∉ projClosure W.val := by
    rw [W.property.1]
    exact fun hy => hx ⟨Y,hy,hr,he⟩
  change ¬ ∀ d : ℕ, ∀ F : HPoly, F.IsHomogeneous d → Vanishes W.val F →
    eval (delta Y) F = 0 at hn
  push Not at hn
  obtain ⟨d,F,hf,hv,hy⟩ := hn
  refine ⟨d,F,hf,(mem_basic_iff he hf).mpr hy, ?_⟩
  rintro z hz ⟨A,ha,-,he'⟩
  exact (mem_basic_iff he' hf).mp hz (hv A ha)

theorem irreducible_points (W : Cone) (h : W.val ⊆ V) :
    IsIrreducible (points V W.val) := by
  have hm : MaximalComponent W.val W.val :=
    ⟨W.property.1,W.property.2,Subset.rfl,fun _ _ _ _ ht => ht⟩
  rw [← range_points h]
  exact hm.irreducible_points.image _ (continuous_include h).continuousOn

theorem recover_frames (W : Cone) (h : W.val ⊆ V) :
    projClosure (reps (points V W.val)) = W.val := by
  refine Subset.antisymm ?_ ?_
  · have hs : reps (points V W.val) ⊆ W.val := by
      rintro Y ⟨-, -, x, ⟨Z,hz,-,hex⟩,he⟩
      rw [← W.property.1]
      intro d F hf hv
      rw [← homogeneousAt_iff hf, ← he, hex, homogeneousAt_iff hf]
      exact hv _ hz
    exact (projClosure_min hs).trans W.property.1.le
  · intro Y hy d F hf hv
    by_contra hn
    obtain ⟨Z,hz,hr,he⟩ := W.property.2.good_nonzero hf (fun hh => hn (hh Y hy))
    let x : ProjectivePoint V := ⟨homogeneousAt Z, Z, h hz, hr, rfl⟩
    exact he (hv Z ⟨h hz,hr,x,⟨Z,hz,hr,rfl⟩,rfl⟩)

theorem recover_points {U : Set (ProjectivePoint V)} (h : IsClosed U) :
    points V (projClosure (reps U)) = U := by
  ext x
  constructor
  · rintro ⟨Y,hy,-,he⟩
    by_contra hn
    obtain ⟨d,F,hf,hxF,hs⟩ := h.isOpen_compl x hn
    apply (mem_basic_iff he hf).mp hxF
    apply hy d F hf
    rintro Z ⟨-,-,z,hz,he'⟩
    by_contra hn'
    exact hs ((mem_basic_iff he' hf).mpr hn') hz
  · intro hx
    obtain ⟨Y,hY,hr,he⟩ := x.represented
    exact ⟨Y,subset_projClosure _ ⟨hY,hr,x,hx,he⟩,hr,he⟩

def pointsObject (W : {W : Cone // W.val ⊆ V}) : IrreducibleCloseds (ProjectivePoint V) :=
  ⟨points V W.val.val, irreducible_points W.val W.property, closed_points W.val⟩

def repsObject (hc : projClosure V = V) (U : IrreducibleCloseds (ProjectivePoint V)) :
    {W : Cone // W.val ⊆ V} :=
  ⟨⟨projClosure (reps U.carrier),projClosure_idem _,(reps_irreducible U.isIrreducible').closure⟩,
    (projClosure_min (show reps U.carrier ⊆ V from fun _ h => h.1)).trans hc.le⟩

def closedOrderIso (hc : projClosure V = V) :
    {W : Cone // W.val ⊆ V} ≃o IrreducibleCloseds (ProjectivePoint V) where
  toFun := pointsObject
  invFun := repsObject hc
  left_inv := fun W => Subtype.ext (Subtype.ext (recover_frames W.val W.property))
  right_inv := fun U => IrreducibleCloseds.ext (recover_points U.isClosed')
  map_rel_iff' := by
    intro W T
    change points V W.val.val ⊆ points V T.val.val ↔ W.val.val ⊆ T.val.val
    constructor
    · intro h
      rw [← recover_frames W.val W.property, ← recover_frames T.val T.property]
      apply projClosure_min
      rintro Y ⟨hy,hr,x,hx,he⟩
      exact ⟨hy,hr,x,h hx,he⟩
    · rintro h x ⟨Y,hy,hr,he⟩
      exact ⟨Y,h hy,hr,he⟩

theorem dimension_eq (hc : projClosure V = V) :
    projectiveDim V = topologicalKrullDim (ProjectivePoint V) :=
  Order.krullDim_eq_of_orderIso (closedOrderIso hc)

theorem dimension_cone (W : Cone) :
    topologicalKrullDim (ProjectivePoint W.val) = (Order.height W : WithBot ℕ∞) :=
  (dimension_eq W.property.1).symm.trans (projectiveDim_cone W)

end ProjectivePoint
end Boundary.Pivot.Plucker
