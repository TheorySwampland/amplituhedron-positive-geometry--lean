import Boundary.Central
import Boundary.Separation
import Boundary.OpenData

/-! # Matching the central chart to the external data and the reference point -/

noncomputable section

open Filter Topology Boundary.Affine

namespace Boundary

variable {Q : Variety Idx}

attribute [local irreducible] Positive Matrix.det

theorem centralGraph_eq_centralPoint (g : Reach.Graph) :
    centralGraph g = centralPoint (graphFrame g) := rfl

theorem bottomExt_eq_graphFrame (y : Coord) : bottomExt y = graphFrame (bottom y) := rfl

theorem referencePoint_eq_centralGraph : referencePoint = centralGraph Reach.graph₀ := by
  have hd : Reach.minor (Reach.D₀ 4) (Reach.D₀ 5) ≠ 0 := by rw [Reach.tail_ref]; norm_num
  exact congrArg centralPoint (normalize_eq_graphFrame (D := Reach.D₀) hd)

theorem bottom_referencePoint : bottom referencePoint = Reach.graph₀ := by
  rw [referencePoint_eq_centralGraph, bottom_centralGraph]

theorem referencePoint_mem_of_eventually {g : Reach.Graph}
    (h : ∀ᶠ t in 𝓝 g, centralGraph t ∈ realLocus Q) :
    referencePoint ∈ realLocus Q := by
  rw [referencePoint_eq_centralGraph]
  exact centralGraph_mem_of_eventually h _

/-- The discriminant test and graph pivots in `OpenData` specialize
directly to the fixed point of the separation argument. -/
theorem OpenData.valid_referencePoint {Z : Data} (h : OpenData Z Reach.graph₀) :
    Transversal.Valid (bottomExt referencePoint) (leafNine Z) (leafTen Z) := by
  rw [bottomExt_eq_graphFrame, bottom_referencePoint]
  exact h.2

/-- Pull the open family back along the projection to the lower rows. -/
theorem OpenData.near_referencePoint {Z : Data}
    (h : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g) :
    ∀ᶠ y in 𝓝 referencePoint, OpenData Z (bottom y) := by
  have hc := continuous_bottom.tendsto referencePoint
  rw [bottom_referencePoint] at hc
  exact hc.eventually h

theorem eventually_openData_at_referencePoint :
    ∀ᶠ Z in 𝓝 sample, Positive Z ∧
      Transversal.Valid (bottomExt referencePoint) (leafNine Z) (leafTen Z) ∧
      ∀ᶠ y in 𝓝 referencePoint, OpenData Z (bottom y) :=
  eventually_openData.mono fun _ h ↦
    ⟨h.1, OpenData.valid_referencePoint h.2.self_of_nhds, OpenData.near_referencePoint h.2⟩

/-- Two graph patches suffice. One may come from a closed fourth wall.
The other supplies the strict negative discriminant on the open side.
The parent boundary hypothesis concerns real points near that second
patch only. -/
theorem fourth_patch_of_two_graphs {P : Variety Idx} {S : Set Coord}
    {g : Reach.Graph} {Z : Data}
    (hQ : ∀ᶠ t in 𝓝 g, centralGraph t ∈ realLocus Q)
    (ho : OpenData Z Reach.graph₀)
    (hr : ∀ᶠ y in 𝓝 referencePoint, y ∈ realLocus Q → rowEquations (leafNine Z) (leafTen Z) y)
    (hb : ∀ᶠ y in 𝓝 referencePoint, central y → y ∈ Affine.boundary P S) :
    (¬ Required 12 Q (induced P S Q)) ∧
      ∃ U : Set Coord, IsOpen U ∧ referencePoint ∈ U ∧
        ∃ V : Set (Fin 8 → ℝ), IsOpen V ∧ V.Nonempty ∧
          Nonempty ((ri (realLocus Q) (induced P S Q) ∩ U : Set Coord) ≃ₜ V) := by
  have hv := ho.valid_referencePoint
  have hz := eventually_central_of_rowEquations hv hr
  have hall (y : Coord) (hy : central y) : y ∈ realLocus Q := by
    rw [← centralGraph_bottom hy]
    exact centralGraph_mem_of_eventually hQ _
  have he := eventually_central_equalities hall hz hb
  exact ⟨not_required_of_rowEquations (referencePoint_mem_of_eventually hQ) hv hr hb,
    exists_eight_patch central_referencePoint (he.mono fun _ hy ↦ hy.2.2)⟩

end Boundary
