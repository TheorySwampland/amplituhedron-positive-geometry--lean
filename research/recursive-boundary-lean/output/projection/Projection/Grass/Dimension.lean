import Projection.Grass.Affine
import Projection.Grass.Ring
import Projection.Normal.Chart

/-!
# Dimension of the target Grassmannian as a Zariski space of points

Each graph chart is an open embedding of affine point space. A chart
meeting one irreducible closed set sees the entire interval of irreducible
closed sets above it. This gives the global upper bound. One chart suffices
for the lower bound.
-/

noncomputable section

namespace Boundary.Projective.Chart

open Set Topology TopologicalSpace Projectivization Canonical MvPolynomial

variable {k : ℕ} (e : Positions k)

local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι
local instance {ι : Type} : TopologicalSpace (ι → ℂ) := AffineSpace.topology ι

theorem complex_continuous : Continuous (param (K := ℂ) e) := by
  apply continuous_def.mpr
  intro U hu y hy
  obtain ⟨d,F,hf,hp,hs⟩ := hu _ hy
  have he (x : Index k → ℂ) :
      x ∈ AffineSpace.basic (restrict e F) ↔ param e x ∈ nonzeroSet F := by
    apply not_congr
    rw [eval_restrict]
    exact (homogeneous_vanish _ hf).symm
  exact ⟨_,(he y).mpr hp,fun x hx => hs ((he x).mp hx)⟩

theorem complex_coords_open {U : Set (Index k → ℂ)} (hu : IsOpen U) :
    IsOpen (affineOpen (pivot e) ∩ coords e ⁻¹' U) := by
  intro x hx
  obtain ⟨f,hf,hs⟩ := hu _ hx.2
  have he (y : CLine (Labels k)) :
      eval ((y.rep (pivot e))⁻¹ • y.rep) (rename (entry e) f) = eval (coords e y) f := by
    rw [eval_rename]
    have he' : ((y.rep (pivot e))⁻¹ • y.rep) ∘ entry e = coords e y :=
      funext fun _ => (div_eq_inv_mul _ _).symm
    rw [he']
  obtain ⟨d,F,hF,hxF,hU⟩ := Normal.polynomial_open (pivot e) (rename (entry e) f)
    x ⟨hx.1,by rw [he];exact hf⟩
  exact ⟨d,F,hF,hxF,fun y hy => ⟨(hU hy).1,hs (by
    change eval (coords e y) f ≠ 0
    rw [← he]
    exact (hU hy).2)⟩⟩

theorem complex_embedding : IsOpenEmbedding (chart e (grass_eq_range k)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((complex_continuous e).subtype_mk _) (chart_injective _ _) ?_
  intro U hu
  rw [image_chart]
  exact (complex_coords_open e hu).preimage continuous_subtypeVal

theorem dimension_of_cover {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : ∀ x : B, ∃ f : A → B, IsOpenEmbedding f ∧ x ∈ Set.range f) :
    topologicalKrullDim B ≤ topologicalKrullDim A := by
  rw [topologicalKrullDim,Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro Z
  obtain ⟨x,hx⟩ := Z.isIrreducible'.nonempty
  obtain ⟨f,hf,y,rfl⟩ := h x
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding f hf
  obtain ⟨T,he⟩ := e.surjective ⟨Z,y,hx⟩
  have hz : IrreducibleCloseds.map f hf.continuous T = Z := congrArg Subtype.val he
  rw [← hz,hf.coheight_map]
  exact Order.coheight_le_krullDim T

theorem grass_dimension (k : ℕ) : topologicalKrullDim (grass k) = 4 * (k : WithBot ℕ∞) := by
  let e : Positions k := finSumFinEquiv.symm
  have hl := (complex_embedding e).isInducing.topologicalKrullDim_le
  have hu : topologicalKrullDim (grass k) ≤ topologicalKrullDim (Index k → ℂ) := by
    apply dimension_of_cover
    intro x
    obtain ⟨b,hb⟩ := chart_cover (grass_eq_range k) x
    exact ⟨_,complex_embedding b,hb⟩
  rw [le_antisymm hu hl,AffineSpace.dimension]
  simp [Nat.card_eq_fintype_card,Index,mul_comm]

end Boundary.Projective.Chart
