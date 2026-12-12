import Boundary.PhysicalChart
import Boundary.LeafRow
import Boundary.Opposite
import Boundary.CenterChart
import Boundary.ChartData

/-!
# A real open patch in the fourth child

The two eight-dimensional families serve different purposes. The one with
all openings closed places the central graph in the complex fourth face.
The one with a positive fourth opening reaches the real third region from
inside, with an excluded reflection tending to the same point. The rank
equations must hold even at real points without a real lift.
-/

noncomputable section

open Filter Topology Set

namespace Boundary

open Boundary.Affine FourStep Pivot

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

theorem Affine.realLocus_closed {ι : Type} (P : Variety ι) : IsClosed (realLocus P) := by
  apply isClosed_of_closure_subset
  intro x hx
  refine mem_realLocus.mpr fun p hp => ?_
  let f := fun y => MvPolynomial.eval (cx y) p
  have hc : Continuous f := (MvPolynomial.continuous_eval p).comp continuous_cx
  have h : realLocus P ⊆ {y | f y = 0} := fun _ hy => mem_realLocus.mp hy p hp
  exact closure_minimal h (isClosed_eq hc continuous_const) hx

namespace Pivot

variable {Z : Data}

/-- Assemble the chart identities before applying normalization. The domain
and the physical matrix are kept together for each later specialization. -/
structure DataChart (M : Data) where
  win : Window Idx
  model : Orthant win walls (region M)
  last : win.patch walls = Reach.fourthChart M
  inside : Chain win (region M) → Reach.thirdChart M ⊆ S₃ win (region M)
  outside : ∀ v : Chart, (rowFamily M).Good v →
    (∀ i : Fin 4, i < 3 → v i (opening i) = 0) →
    flatten ((rowFamily M).forward v) ∈ realLocus (win.face third)

def dataChart {M : Data} (h : Positive M) (hi : InBasis M) : DataChart M where
  win := window h hi
  model := actual_orthant h hi
  last := Set.ext fun y => fourth_patch h hi (y := y)
  inside := by
    rintro chain _ ⟨a,b,x,t,hc,ht,_,rfl⟩
    exact third_region h hi chain hc ht
  outside := third_locus h hi

def normalizedChart (hZ : Positive Z) : DataChart (normalized Z) :=
  dataChart (M := normalized Z) (normalized_positive (n := 8) hZ)
    (headBlock_normalized (n := 8) hZ)

abbrev physicalWindow (hZ : Positive Z) : Window Idx := (normalizedChart hZ).win

theorem physical_orthant (hZ : Positive Z) :
    Orthant (physicalWindow hZ) walls (region (normalized Z)) :=
  (normalizedChart hZ).model

theorem fourth_patch_eq (hZ : Positive Z) :
    (physicalWindow hZ).patch walls = Reach.fourthChart (normalized Z) :=
  (normalizedChart hZ).last

theorem closed_graph_mem (hZ : Positive Z) {g : Reach.Graph} (hc : ClosedData Z g) :
    centralGraph g ∈ realLocus ((physicalWindow hZ).face walls) := by
  have hsub : Reach.fourthChart (normalized Z) ⊆ realLocus ((physicalWindow hZ).face walls) :=
    subset_realLocus_iff.mpr <| by rw [Window.face_equations, fourth_patch_eq]
  exact closure_minimal hsub (realLocus_closed _) (hc.mem_fourthChart_closure hZ)

theorem rank_equations_near (hZ : Positive Z) (ho : OpenData Z Reach.graph₀) :
    ∀ᶠ y in 𝓝 referencePoint, y ∈ realLocus ((physicalWindow hZ).face walls) →
      rowEquations (leafNine Z) (leafTen Z) y := by
  have he : ((physicalWindow hZ).face walls).asIdeal =
      equations (Reach.fourthChart (normalized Z)) := by
    rw [Window.face_equations, fourth_patch_eq]
  apply eventually_rowEquations_of_fourLeafRows he _ ho.valid_referencePoint
  rintro _ ⟨a, b, x, _, hp, rfl⟩
  exact fourLeafRows_normalized_sparse hZ hp

theorem third_inclusion (hZ : Positive Z) (chain : Chain (physicalWindow hZ) (region (normalized Z))) :
    Reach.thirdChart (normalized Z) ⊆ S₃ (physicalWindow hZ) (region (normalized Z)) :=
  (normalizedChart hZ).inside chain

theorem true_boundary_near (hZ : Positive Z)
    (chain : Chain (physicalWindow hZ) (region (normalized Z)))
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g) :
    ∀ᶠ y in 𝓝 referencePoint, central y →
      y ∈ Affine.boundary ((physicalWindow hZ).face third)
        (S₃ (physicalWindow hZ) (region (normalized Z))) := by
  have hM := normalized_positive (n := 8) hZ
  have hI := headBlock_normalized (n := 8) hZ
  filter_upwards [OpenData.near_referencePoint ho] with y hy hcent
  have hcl : y ∈ closure (Reach.thirdChart (normalized Z)) := by
    simpa only [centralGraph_bottom hcent] using hy.mem_thirdChart_closure hZ
  exact boundary_of_third hI hM hcent hcl chain.thirdClosed (third_inclusion hZ chain)
    (fun _ h => chain.thirdPatch.subset h) (fun _ h => h) (normalizedChart hZ).outside

/-- An independent geometric conclusion on a verified chain. It gives the
wrong-dimensional open patch itself in addition to failure of the recursion. -/
theorem fourth_defect (hZ : Positive Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g)
    (chain : Chain (physicalWindow hZ) (region (normalized Z))) :
    (¬ Required 12 ((physicalWindow hZ).face walls)
      (S₄ (physicalWindow hZ) (region (normalized Z)))) ∧
      ∃ U : Set Coord, IsOpen U ∧ referencePoint ∈ U ∧
        ∃ V : Set (Fin 8 → ℝ), IsOpen V ∧ V.Nonempty ∧
          Nonempty ((ri (realLocus ((physicalWindow hZ).face walls))
            (S₄ (physicalWindow hZ) (region (normalized Z))) ∩ U : Set Coord) ≃ₜ V) :=
  fourth_patch_of_two_graphs (hc.mono fun _ h => closed_graph_mem hZ h)
    ho.self_of_nhds (rank_equations_near hZ ho.self_of_nhds)
    (true_boundary_near hZ chain ho)

/-- If any earlier A.1 condition fails, the recursion already fails there.
Otherwise every component and region used above is the prescribed one. -/
theorem recursion_fails (hZ : Positive Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) :
    ¬ Required 16 (ambient Idx) (region (normalized Z)) := by
  intro h
  obtain ⟨chain, h₄⟩ := descend_four (physical_orthant hZ) h
  exact (fourth_defect hZ ho hc chain).1 h₄

end Pivot
end Boundary
