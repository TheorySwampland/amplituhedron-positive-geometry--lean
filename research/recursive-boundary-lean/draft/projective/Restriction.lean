import Boundary.ProjectiveReal
import Boundary.ProjectiveSign
import Boundary.Localization
import Boundary.AtlasChart
import Boundary.Defect
import Mathlib.RingTheory.KrullDimension.Field

/-!
# From homogeneous equations and the space of real planes to the chart test

Draft, outside the checked import graph. This is the projective version of
the necessary condition in size (4,10), with no residue axiom. Its parent
boundary and all its children live on the space of real four-planes.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Affine Set MvPolynomial Filter Topology

attribute [local irreducible] Positive Matrix.det Matrix.inv

/-- A nonempty affine coordinate chart witnessing the dimension of an
irreducible projective component. Permuting the eight coordinates is
enough to cover the Grassmannian by standard graphs. -/
def HasDimension (V : Set CFrame) (n : ℕ) : Prop :=
  ∃ e : Equiv.Perm (Fin 8), ∃ P : Variety Idx,
    (graph ⁻¹' {Y : CFrame | Y.submatrix id e ∈ V}).Nonempty ∧
    vanishingIdeal ℂ (graph ⁻¹' {Y : CFrame | Y.submatrix id e ∈ V}) = P.asIdeal ∧
    dim P = n

theorem compactify_dim {P : Variety Idx} {n : ℕ} (hd : dim P = n) :
    HasDimension (compactify P) n := by
  refine ⟨Equiv.refl _, P, ?_, ?_, hd⟩
  · exact compactify_meets P
  · exact compactify_chart_ideal P

/-- Projective sign conditions are applied to a common scalar multiple
of the entire vector of maximal minors of each representative. -/
def ProjectiveSigns (S : Set Plane) : Prop :=
  ∃ T : Set (Label → ℝ), HomogeneousUnion T ∧
    ∀ (Y : Frame) (V : Plane), rowSpace Y = V.space →
      (V ∈ S ↔ ∃ t : ℝ, t ≠ 0 ∧ t • delta Y ≠ 0 ∧ t • delta Y ∈ T)

variable {B : Mat 8 8 ℝ} {S : Set Plane} {V : Set CFrame}

theorem ProjectiveSigns.pullback (h : ProjectiveSigns S) (hB : B.det ≠ 0) :
    FiniteSigns (graphPoint B hB ⁻¹' S) := by
  obtain ⟨T, hT, h⟩ := h
  have hh := hT.finiteSigns_graph positions1278 B (id : Label → Label)
  let R := {x : Coord | ∃ t : ℝ, t ≠ 0 ∧
    t • delta (graphFrameIn positions1278 x * B) ≠ 0 ∧
    t • delta (graphFrameIn positions1278 x * B) ∈ T}
  have he : graphPoint B hB ⁻¹' S = R := by
    ext x
    rw [mem_preimage]
    exact h (graphFrameIn positions1278 x * B) (graphPoint B hB x)
      (by rw [graphFrameIn_1278]; rfl)
  rw [he]
  exact hh

def realBoundary (B : Mat 8 8 ℝ) (V : Set CFrame) (S : Set Plane) :=
  S \ ri (realPart B V) S

def algebraicBoundary (B : Mat 8 8 ℝ) (V : Set CFrame) (S : Set Plane) :=
  projClosure (toComplex '' ambientFrames B (realBoundary B V S))

def subregion (B : Mat 8 8 ℝ) (V : Set CFrame) (S : Set Plane) (W : Set CFrame) :=
  realPart B W ∩ closure (ri (realPart B W) (realPart B W ∩ realBoundary B V S))

structure RegionAt (B : Mat 8 8 ℝ) (V : Set CFrame) (S : Set Plane) (n : ℕ) : Prop where
  sub : S ⊆ realPart B V
  closed : IsClosed S
  dense : realPart B V ∩ closure (ri (realPart B V) S) = S
  atlas : Nonempty (ChartedSpace (Fin n → ℝ) (ri (realPart B V) S))
  signs : ProjectiveSigns S

def ProjectiveRequired (B : Mat 8 8 ℝ) : ℕ → Set CFrame → Set Plane → Prop
  | 0, V, S => RegionAt B V S 0
  | n+1, V, S => RegionAt B V S (n+1) ∧
      ∀ W, MaximalComponent W (algebraicBoundary B V S) → HasDimension W n →
        ProjectiveRequired B n W (subregion B V S W)

theorem RegionAt.restrict {n : ℕ} (h : RegionAt B V S n) (hB : B.det ≠ 0)
    {P : Variety Idx} (hP : graphPoint B hB ⁻¹' realPart B V = realLocus P)
    (hd : dim P = n) : RegularRegion P (graphPoint B hB ⁻¹' S) n :=
  regularRegion_preimage (graphPoint_isOpenEmbedding B hB) hP h.sub h.closed h.dense h.atlas
    hd (h.signs.pullback hB)

/-- Restriction uses global irreducible components of the complex homogeneous
boundary. No closure of an inverse image of a sparse positive stratum occurs
in the projective hypothesis. -/
theorem restrict_required (hB : B.det ≠ 0) {n : ℕ} {P : Variety Idx}
    (h : ProjectiveRequired B n V S)
    (hP : graphPoint B hB ⁻¹' realPart B V = realLocus P) (hd : dim P = n) :
    Required n P (graphPoint B hB ⁻¹' S) := by
  induction n generalizing P V S with
  | zero => exact RegionAt.restrict h hB hP hd
  | succ n ih =>
    refine ⟨h.1.restrict hB hP hd, ?_⟩
    intro Q hQ
    have hc : (equations (graphPoint B hB ⁻¹' realBoundary B V S)).IsMinimalPrime Q.asIdeal := by
      rw [realBoundary, ← boundary_preimage (graphPoint_isOpenEmbedding B hB) hP]
      exact hQ.1
    obtain ⟨hcomp, hreal⟩ := actual_component B hB _ Q hc
    have hdim : dim Q = n := by
      have he := hQ.2.trans hd
      rw [Nat.cast_succ] at he
      exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp he.le) ((ENat.add_le_add_iff_right ENat.one_ne_top).mp he.ge)
    have hs := h.2 (compactify Q) hcomp (compactify_dim hdim)
    rw [induced_preimage (graphPoint_isOpenEmbedding B hB) hP hreal]
    exact ih hs hreal hdim

theorem dimension_ambient : dim (ambient Idx) = 16 := by
  change Order.coheight (⊥ : PrimeSpectrum (MvPolynomial Idx ℂ)) = 16
  apply WithBot.coe_inj.mp
  rw [Order.coheight_bot_eq_krullDim, ← ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  norm_num [Nat.card_eq_fintype_card, Idx]

theorem univ_chart (hB : B.det ≠ 0) :
    graphPoint B hB ⁻¹' realPart B univ = realLocus (ambient Idx) := by
  rw [ambient_real]
  exact eq_univ_of_forall fun x => ⟨lift (unflatten x), rfl, mem_univ _⟩

/-- Projective necessary condition refuted on the same open set, subject to
all preceding drafts compiling and their definitions matching the intended
homogeneous semantics. -/
theorem projective_failure {Z : Data} (hZ : Positive Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) :
    ¬ ProjectiveRequired (headBlock Z) 16 univ (amplituhedron Z) := by
  intro h
  have hd := (headBlock_pos (n := 8) hZ).ne'
  have ha := restrict_required hd h (univ_chart hd) dimension_ambient
  rw [graphPoint_preimage_amplituhedron] at ha
  exact recursion_fails hZ ho hc ha

/-- All descendants are taken on the space of real planes. The complex
homogeneous coordinates are referred to the first eight rows of positive Z. -/
def ProjectiveTest (Z : Data) : Prop :=
  ProjectiveRequired (headBlock Z) 16 univ (amplituhedron Z)

theorem projective_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ ProjectiveTest Z := by
  filter_upwards [eventually_bothData] with Z h
  exact ⟨h.1, projective_failure h.1 h.2.1 h.2.2⟩

theorem projective_counterexample {U : Set Data} (hu : RealZariskiOpen U) (hne : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ ¬ ProjectiveTest Z :=
  hu.meets hne projective_near

theorem projective_fixed_failure : ¬ GenericPositive ProjectiveTest := by
  rintro ⟨U, hu, hne, h⟩
  obtain ⟨Z,hZ,hp,ha⟩ := projective_counterexample hu hne
  exact ha (h Z hZ hp)

/-- The only implication needed for a future complete formulation concerns
the single size (4,10) and positive external data. -/
theorem projective_transfer {G : ∀ k n : ℕ, Mat n (k+4) ℝ → Prop}
    (hi : ∀ Z : Data, Positive Z → G 4 10 Z → ProjectiveTest Z) : ¬ EverySize G := by
  intro h
  obtain ⟨U, ho, hn, hG⟩ := h 4 10 (by decide) (by decide)
  obtain ⟨Z, hz, hp, hf⟩ := projective_counterexample ho hn
  exact hf (hi Z hp (hG Z hz hp))

end Boundary.Pivot.Plucker
