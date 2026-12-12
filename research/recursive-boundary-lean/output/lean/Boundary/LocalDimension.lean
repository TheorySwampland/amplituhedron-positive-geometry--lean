import Boundary.Dimension
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# An open patch in the induced topology obstructs a manifold chart

Use the inverse chart on the part of its target that maps into the
given open neighborhood. A continuous coordinate projection injective
there would give a continuous injection from an open subset of the model
space into fewer coordinates.
-/

namespace Boundary

/-- If an ambient coordinate function separates the points of a nonempty
relatively open patch of `S`, any chart of `S` there has at most as many
coordinates as this function. No separation or smoothness of the ambient
space is required. -/
theorem chart_patch_contradiction {α : Type*} [TopologicalSpace α]
    {m n : ℕ} (hmn : m < n)
    (S : Set α) [ChartedSpace (Fin n → ℝ) S] {p : α} (hp : p ∈ S)
    (g : α → Fin m → ℝ) (hc : Continuous g)
    (U : Set α) (hu : IsOpen U) (hpu : p ∈ U) (hi : Set.InjOn g (S ∩ U)) :
    False := by
  let x : S := ⟨p, hp⟩
  let e := chartAt (Fin n → ℝ) x
  let V := e.target ∩ e.symm ⁻¹' ((Subtype.val : S → α) ⁻¹' U)
  have hV : IsOpen V := e.isOpen_inter_preimage_symm (hu.preimage continuous_subtypeVal)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hne : V.Nonempty := by
    refine ⟨e x, e.map_source hx, ?_⟩
    change (e.symm (e x)).1 ∈ U
    rw [e.left_inv hx]
    exact hpu
  have hv (y) (hy : y ∈ V) : (e.symm y).1 ∈ S ∩ U :=
    ⟨(e.symm y).2, hy.2⟩
  have hcont : ContinuousOn (fun y ↦ g (e.symm y).1) V :=
    (hc.comp (continuous_subtypeVal : Continuous (Subtype.val : S → α))).comp_continuousOn
      (e.continuousOn_symm.mono Set.inter_subset_left)
  apply no_injection_of_lt hmn V hV hne _ hcont
  intro y hy z hz he
  exact e.symm.injOn hy.1 hz.1 (Subtype.ext (hi (hv y hy) (hv z hz) he))

/-- The twelve- versus eight-dimensional obstruction in Appendix A.1. -/
theorem chart_patch_12_8 {α : Type*} [TopologicalSpace α]
    (S : Set α) [ChartedSpace (Fin 12 → ℝ) S] {p : α} (hp : p ∈ S)
    (g : α → Fin 8 → ℝ) (hc : Continuous g)
    (U : Set α) (hu : IsOpen U) (hpu : p ∈ U) (hi : Set.InjOn g (S ∩ U)) :
    False :=
  chart_patch_contradiction (by decide : 8 < 12) S hp g hc U hu hpu hi

end Boundary
