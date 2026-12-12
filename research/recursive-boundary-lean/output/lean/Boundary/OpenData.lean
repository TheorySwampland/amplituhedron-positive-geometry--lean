import Boundary.Generic
import Boundary.Sample
import Boundary.Normalize
import Boundary.Reach
import Boundary.Transversal

/-!
# Positive external data and the eight free plane coordinates

The neighborhood in this file is taken in the full external matrix space.
The graph neighborhood has eight real parameters. Its two-frame section is
reached by the open fourth wall, and the rank equations force every real
projected vector to belong to that two-frame. Membership of these planes
in a recursive boundary region is a separate question.
-/

noncomputable section

namespace Boundary

open Filter Topology Reach

attribute [local irreducible] Positive Matrix.det

/-- Canonical normalized representative of the variable two-plane. -/
def graphFrame (g : Graph) : Columns :=
  ![g 0, g 1, g 2, g 3, ![1, 0], ![0, 1]]

theorem graphFrame_normalized (g : Graph) : Transversal.Normalized (graphFrame g) :=
  ⟨rfl, rfl⟩

theorem graphFrame_apply (g : Graph) (i : Fin 4) :
    graphFrame g i.castSucc.castSucc = g i := by
  fin_cases i <;> rfl

theorem continuous_graphFrame : Continuous graphFrame := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_apply 3
  · exact continuous_const
  · exact continuous_const

theorem normalize_eq_graphFrame {D : Columns} (h : minor (D 4) (D 5) ≠ 0) :
    Transversal.normalize D = graphFrame (graphOf D) := by
  have hn := Transversal.normalized h
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hn.1
  · exact hn.2

theorem normalize_frameOf {D : Columns} (h : minor (D 4) (D 5) ≠ 0) (g : Graph) :
    Transversal.normalize (frameOf D g) = graphFrame g := by
  rw [normalize_eq_graphFrame (D := frameOf D g) h, graphOf_frameOf h]

/-- The two independent, open conditions needed in the rank-two chart. -/
def OpenData (Z : Data) (g : Graph) : Prop :=
  Reachable (externalLeaf Z) (frameOf D₀ g) ∧
    Transversal.Valid (graphFrame g) (leafNine Z) (leafTen Z)

theorem reference_valid_external :
    Transversal.Valid (graphFrame graph₀) (leafNine sample) (leafTen sample) := by
  have hd : minor (D₀ 4) (D₀ 5) ≠ 0 := by rw [tail_ref]; norm_num
  rw [graph₀, ← normalize_eq_graphFrame hd, leafNine_sample, leafTen_sample]
  exact Transversal.reference_valid

theorem openData_joint :
    ∀ᶠ p : Data × Graph in 𝓝 (sample, graph₀), OpenData p.1 p.2 := by
  have ha : ContinuousAt (fun p : Data × Graph => externalLeaf p.1) (sample, graph₀) :=
    ContinuousAt.comp' (x := (sample, graph₀)) (f := Prod.fst) (g := externalLeaf)
      (continuousAt_externalLeaf sample_positive) continuous_fst.continuousAt
  have hs : ContinuousAt (fun p : Data × Graph => p.2) (sample, graph₀) :=
    continuous_snd.continuousAt
  have hT : Tendsto (fun p : Data × Graph => (externalLeaf p.1, p.2))
      (𝓝 (sample, graph₀)) (𝓝 (externalLeaf sample, graph₀)) :=
    (ha.prodMk hs).tendsto
  rw [externalLeaf_sample] at hT
  have hr : ∀ᶠ p : Data × Graph in 𝓝 (sample, graph₀),
      Reachable (externalLeaf p.1) (frameOf D₀ p.2) := hT.eventually eventually_graph
  refine hr.and ?_
  exact Transversal.Valid.eventually (p := (sample, graph₀)) (E := fun p : Data × Graph => graphFrame p.2)
    (u := fun p => leafNine p.1) (v := fun p => leafTen p.1) reference_valid_external
    (continuous_graphFrame.comp continuous_snd).continuousAt
    (ContinuousAt.comp' (x := (sample, graph₀)) (f := Prod.fst) (g := leafNine)
      (continuousAt_leafNine sample_positive) continuous_fst.continuousAt)
    (ContinuousAt.comp' (x := (sample, graph₀)) (f := Prod.fst) (g := leafTen)
      (continuousAt_leafTen sample_positive) continuous_fst.continuousAt)

/-- The external neighborhood is not restricted to normalized matrices. -/
theorem eventually_openData :
    ∀ᶠ Z in 𝓝 sample, Positive Z ∧ ∀ᶠ g in 𝓝 graph₀, OpenData Z g := by
  have hp : ∀ᶠ Z in 𝓝 sample, Positive Z := positive_isOpen.mem_nhds sample_positive
  exact hp.and openData_joint.curry_nhds

/-- The *same* nonempty open graph set works throughout an open neighborhood
of external matrices. -/
theorem openData_rectangle :
    ∃ U : Set Data, ∃ V : Set Graph, IsOpen U ∧ sample ∈ U ∧ IsOpen V ∧ graph₀ ∈ V ∧
      ∀ Z ∈ U, Positive Z ∧ ∀ g ∈ V, OpenData Z g := by
  have h : {p : Data × Graph | OpenData p.1 p.2} ∈ 𝓝 (sample, graph₀) :=
    openData_joint
  obtain ⟨U, V, hu, h₀, hv, h₁, hprod⟩ := mem_nhds_prod_iff'.mp h
  refine ⟨U ∩ {Z | Positive Z}, V, hu.inter positive_isOpen, ⟨h₀, sample_positive⟩, hv, h₁, ?_⟩
  intro Z hZ
  exact ⟨hZ.2, fun g hg => @hprod (Z, g) ⟨hZ.1, hg⟩⟩

/-- No nonempty real Zariski open can avoid these test data. -/
theorem RealZariskiOpen.meets_openData {U : Set Data} (hU : RealZariskiOpen U)
    (hne : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ ∀ᶠ g in 𝓝 graph₀, OpenData Z g :=
  hU.meets hne eventually_openData

end Boundary
