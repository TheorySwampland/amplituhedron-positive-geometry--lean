import Boundary.OpenData
import Boundary.ClosedLeaf

/-!
# One external open set for the two different plane patches

The closed-wall family gives the open set used for polynomial continuation.
Its center is different from the open-wall point with negative discriminant.
Only the external data are shared.
-/

noncomputable section

namespace Boundary

open Filter Topology Reach

attribute [local irreducible] Positive Matrix.det

def ClosedData (Z : Data) (g : Graph) : Prop :=
  ClosedReachable (leafNine Z) (leafTen Z) (frameOf D₁ g)

theorem closedData_joint :
    ∀ᶠ p : Data × Graph in 𝓝 (sample, graphOf D₁), ClosedData p.1 p.2 := by
  have hn : ContinuousAt (fun p : Data × Graph => leafNine p.1) (sample, graphOf D₁) :=
    ContinuousAt.comp' (x := (sample, graphOf D₁)) (f := Prod.fst) (g := leafNine)
      (continuousAt_leafNine sample_positive) continuous_fst.continuousAt
  have ht : ContinuousAt (fun p : Data × Graph => leafTen p.1) (sample, graphOf D₁) :=
    ContinuousAt.comp' (x := (sample, graphOf D₁)) (f := Prod.fst) (g := leafTen)
      (continuousAt_leafTen sample_positive) continuous_fst.continuousAt
  have hs : ContinuousAt (fun p : Data × Graph => p.2) (sample, graphOf D₁) :=
    continuous_snd.continuousAt
  have hT : Tendsto (fun p : Data × Graph => ((leafNine p.1, leafTen p.1), p.2))
      (𝓝 (sample, graphOf D₁)) (𝓝 ((leafNine sample, leafTen sample), graphOf D₁)) :=
    ((hn.prodMk ht).prodMk hs).tendsto
  rw [leafNine_sample, leafTen_sample] at hT
  exact hT.eventually eventually_closed_graph

theorem eventually_bothData :
    ∀ᶠ Z in 𝓝 sample, Positive Z ∧ (∀ᶠ g in 𝓝 graph₀, OpenData Z g) ∧
      ∀ᶠ g in 𝓝 (graphOf D₁), ClosedData Z g := by
  filter_upwards [eventually_openData, closedData_joint.curry_nhds] with Z ho hc
  exact ⟨ho.1, ho.2, hc⟩

/-- Two fixed open sets in the eight plane coordinates, for one and the same
open set in the eighty original external entries. -/
theorem bothData_rectangle :
    ∃ U : Set Data, ∃ V W : Set Graph, IsOpen U ∧ sample ∈ U ∧
      IsOpen V ∧ graph₀ ∈ V ∧ IsOpen W ∧ graphOf D₁ ∈ W ∧
      ∀ Z ∈ U, Positive Z ∧ (∀ g ∈ V, OpenData Z g) ∧ ∀ g ∈ W, ClosedData Z g := by
  obtain ⟨U, V, hu, hs, hv, h₀, hopen⟩ := openData_rectangle
  have h : {p : Data × Graph | ClosedData p.1 p.2} ∈ 𝓝 (sample, graphOf D₁) :=
    closedData_joint
  obtain ⟨U', W, hu', hs', hw, h₁, hclosed⟩ := mem_nhds_prod_iff'.mp h
  refine ⟨U ∩ U', V, W, hu.inter hu', ⟨hs, hs'⟩, hv, h₀, hw, h₁, ?_⟩
  intro Z hZ
  obtain ⟨hz, ho⟩ := hopen Z hZ.1
  exact ⟨hz, ho, fun g hg => @hclosed (Z, g) ⟨hZ.2, hg⟩⟩

theorem RealZariskiOpen.meets_bothData {U : Set Data} (hU : RealZariskiOpen U)
    (hne : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ (∀ᶠ g in 𝓝 graph₀, OpenData Z g) ∧
      ∀ᶠ g in 𝓝 (graphOf D₁), ClosedData Z g :=
  hU.meets hne eventually_bothData

end Boundary
