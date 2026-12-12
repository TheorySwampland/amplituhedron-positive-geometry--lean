import Boundary.RationalSquare
import Boundary.RationalPencil
import Boundary.Defect

/-!
# Failure of normality at the real central point

This independent argument tests the usual convention in Appendix A.2.
It is not imported by the proof of the A.1 obstruction. There is no need
to assume that a real common transversal exists at the central point.
-/

noncomputable section

namespace Boundary.Normal

open Boundary.Affine Transversal QuotientEquation Set Filter Topology
open Reach (Leaf)

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

theorem exists_top_coord {u v : Leaf} {y : Coord} (h : FourLeafRows u v y) :
    ∃ i : Fin 2, topRow y i 0 ≠ 0 := by
  obtain ⟨a,b,x,he⟩ := h
  have hh : a 0 * topRow y 0 0 + b 0 * topRow y 1 0 = 1 := congrFun (he 0) 0
  by_contra! hn
  rw [hn 0,hn 1,mul_zero,mul_zero,add_zero] at hh
  exact zero_ne_one hh

theorem nonnormal_of_generators {P : Variety Idx} {p : Coord} {u v : Leaf} {T : Set Coord}
    (hP : P.asIdeal = equations T) (hp : p ∈ realLocus P)
    (hT : ∀ y ∈ T, FourLeafRows u v y) (hv : Valid (bottomExt p) u v) :
    ¬ IsIntegrallyClosed (LocalRingAt hp) := by
  have hne : T.Nonempty := by
    by_contra hn
    apply P.isPrime.ne_top
    rw [hP, equations, Set.not_nonempty_iff_eq_empty.mp hn, image_empty,
      MvPolynomial.vanishingIdeal_empty]
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := exists_top_coord (hT x hx)
  obtain ⟨hf,hD⟩ := rational_pencil u v i
  have hg : gate u v p ≠ 0 := gate_ne.mpr ⟨hv.h3,hv.h4⟩
  refine not_normal_of_fractions (i := (i.castAdd 2,0)) hP hp ⟨x,hx,hi⟩
    (rat_gate u v) hg hf hD ?_ hv.hdisc
  intro y hy hgy
  exact pencil_square ((hT y hy).equations (gate_ne.mp hgy) i)

def NonNormalAt (P : Variety Idx) (p : Coord) : Prop :=
  ∃ hp : p ∈ realLocus P, ¬ IsIntegrallyClosed (LocalRingAt hp)

theorem nonnormal_at_patch {P : Variety Idx} {p : Coord} {u v : Leaf} {T : Set Coord}
    (hP : P.asIdeal = equations T) (hp : p ∈ realLocus P)
    (hT : ∀ y ∈ T, FourLeafRows u v y) (hv : Valid (bottomExt p) u v) :
    NonNormalAt P p :=
  ⟨hp, nonnormal_of_generators hP hp hT hv⟩

open Pivot FourStep

theorem fourth_non_normal {Z : Data} (hZ : Positive Z) (ho : OpenData Z Reach.graph₀)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) :
    NonNormalAt ((physicalWindow hZ).face walls) referencePoint := by
  have hP := ((physicalWindow hZ).face_equations walls).trans (congrArg equations (fourth_patch_eq hZ))
  have hp := referencePoint_mem_of_eventually (hc.mono fun _ h => closed_graph_mem hZ h)
  refine nonnormal_at_patch hP hp ?_ ho.valid_referencePoint
  rintro _ ⟨a,b,x,_,h,rfl⟩
  exact fourLeafRows_normalized_sparse hZ h

/-- The local ring failure is unconditional on this open family. Its
selection by recursion is a separate implication about the parent sets. -/
theorem open_non_normal :
    ∀ᶠ Z : Data in 𝓝 sample, ∃ hZ : Positive Z,
      NonNormalAt ((physicalWindow hZ).face walls) referencePoint :=
  eventually_bothData.mono fun _ h =>
    ⟨h.1, fourth_non_normal h.1 h.2.1.self_of_nhds h.2.2⟩

end Boundary.Normal
