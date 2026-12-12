import Projection.SourceSign
import TauCeti.Topology.Grassmannian.Plucker
import TauCeti.Topology.Grassmannian.Orthonormal
import Mathlib.Topology.LocalAtTarget

/-!
# The original real Grassmannian topology and the closed nonnegative part

Compare both quotient maps with the ones in Tau Ceti. Use the upstream
compactness theorem via orthonormal frames and Hausdorffness via the
projective Plücker map. The two source orientations are handled together.
-/

noncomputable section

namespace Boundary.Pivot

open Set Topology TauCeti TauCeti.finiteGrassmannian

abbrev RealGrass := finiteGrassmannian ℝ 4 8
abbrev SourceGrass := finiteGrassmannian ℝ 4 10
abbrev SourceRows := finiteFullRankFrame ℝ 4 10
abbrev RealRows := finiteFullRankFrame ℝ 4 8

def asRows (Y : FullFrame) : RealRows :=
  ⟨Y.val.row,linearIndependent_iff_card_eq_finrank_span.mpr
    ((Fintype.card_fin 4).trans Y.property.symm)⟩

def ofRows (Y : RealRows) : FullFrame :=
  ⟨Matrix.of Y.val, (finrank_span_eq_card Y.property).trans (Fintype.card_fin 4)⟩

theorem continuous_asRows : Continuous asRows := by
  have h : Continuous fun Y : FullFrame => Y.val.row := continuous_subtypeVal
  exact h.subtype_mk _

theorem continuous_ofRows : Continuous ofRows := by
  have h : Continuous fun Y : RealRows => Matrix.of Y.val := continuous_subtypeVal
  exact h.subtype_mk _

def realGrassHomeomorph : Plane ≃ₜ RealGrass where
  toFun p := ⟨p.space,p.dimension⟩
  invFun W := ⟨W.val,W.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := plane_quotient.continuous_iff.mpr
    (continuous_frameSpan.comp continuous_asRows)
  continuous_invFun := isQuotientMap_frameSpan.continuous_iff.mpr
    (plane_quotient.continuous.comp continuous_ofRows)

theorem realGrass_submodule (p : Plane) : (realGrassHomeomorph p).val = p.space := rfl

theorem planeHausdorff : T2Space Plane :=
  T2Space.of_injective_continuous realGrassHomeomorph.injective realGrassHomeomorph.continuous

theorem planeCompact : CompactSpace Plane :=
  realGrassHomeomorph.symm.surjective.compactSpace realGrassHomeomorph.symm.continuous

def sourcePart : Set SourceGrass :=
  {W | ∃ C : Source, Nonnegative C ∧ rowSpace C = W.val}

theorem sourcePart_closed : IsClosed sourcePart := by
  have hf : IsQuotientMap (frameSpan : SourceRows → SourceGrass) := isQuotientMap_frameSpan
  apply ((isQuotientMap_iff_isClosed.mp hf).2 sourcePart).mpr
  have h : Continuous fun F : SourceRows => Matrix.of F.val := continuous_subtypeVal
  exact representative_closed.preimage h

theorem sourcePart_compact : IsCompact sourcePart := sourcePart_closed.isCompact

end Boundary.Pivot
