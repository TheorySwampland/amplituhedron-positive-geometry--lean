import Boundary.RowEquation
import Boundary.LocalDimension

/-!
# The last real step of the four-wall argument

The input concerns the actual real locus of the candidate child, and the
actual boundary of its parent. Two rank tests force both top rows to vanish
on a relative neighborhood. The assumed parent boundary then covers that
neighborhood. Taking relative interior and closure preserves it. Projecting
to the lower eight entries contradicts the required twelve-dimensional chart.
-/

noncomputable section

open Filter Topology Boundary.Affine

namespace Boundary

open Transversal (Valid)

variable {P Q : Variety Idx} {S : Set Coord} {p : Coord} {u v : Reach.Leaf}

/-- Every relative open patch of the child locus contained in the parent
boundary survives A.1 regularization as an interior patch. -/
theorem mem_ri_induced_of_local_boundary {ι : Type}
    {R T : Variety ι} {W : Set (Point ι)} {x : Point ι}
    (hx : x ∈ realLocus T)
    (h : ∀ᶠ y in 𝓝 x, y ∈ realLocus T → y ∈ Affine.boundary R W) :
    x ∈ ri (realLocus T) (induced R W T) := by
  refine ⟨hx, ?_⟩
  change ∀ᶠ y in 𝓝[realLocus T] x, y ∈ induced R W T
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h.eventually_nhds] with y hy hyT
  refine ⟨hyT, subset_closure ⟨hyT, ?_⟩⟩
  change ∀ᶠ z in 𝓝[realLocus T] y, z ∈ realLocus T ∩ Affine.boundary R W
  exact eventually_nhdsWithin_iff.mpr (hy.mono fun _ hz hzT ↦ ⟨hzT, hz hzT⟩)

/-- The local equality of real sets appearing in the real-interior
argument. Membership of the whole central family in the complex variety
must be supplied, for instance by continuation from another patch. -/
theorem eventually_central_equalities
    (hc : ∀ y, central y → y ∈ realLocus Q)
    (hz : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → central y)
    (hb : ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary P S) :
    ∀ᶠ y in 𝓝 p, (y ∈ realLocus Q ↔ central y) ∧
      (y ∈ induced P S Q ↔ central y) ∧
      (y ∈ ri (realLocus Q) (induced P S Q) ↔ central y) := by
  have h : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → y ∈ Affine.boundary P S :=
    (hz.and hb).mono fun _ hy hQ ↦ hy.2 (hy.1 hQ)
  filter_upwards [hz, h.eventually_nhds] with y hy hy'
  have hri : central y → y ∈ ri (realLocus Q) (induced P S Q) :=
    fun hcy ↦ mem_ri_induced_of_local_boundary (hc y hcy) hy'
  exact ⟨⟨hy, hc y⟩, ⟨fun hi ↦ hy hi.1,
    fun hcy ↦ mem_of_mem_nhdsWithin (hri hcy).1 (hri hcy).2⟩, ⟨fun hi ↦ hy hi.1, hri⟩⟩

/-- The relative interior fails the real manifold axiom, with no use of
orientation, normality, or a choice of rational form. -/
theorem not_chart_of_central_patch {n : ℕ} (hn : 8 < n)
    (hp : p ∈ realLocus Q)
    (hz : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → central y)
    (hb : ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary P S) :
    ¬ Nonempty (ChartedSpace (Fin n → ℝ) (ri (realLocus Q) (induced P S Q))) := by
  rintro ⟨atlas⟩
  letI := atlas
  have hp' : p ∈ ri (realLocus Q) (induced P S Q) :=
    mem_ri_induced_of_local_boundary hp
      ((hz.and hb).mono fun _ hy hQ ↦ hy.2 (hy.1 hQ))
  obtain ⟨U, hU, ho, hpu⟩ := eventually_nhds_iff.mp hz
  apply chart_patch_contradiction hn (ri (realLocus Q) (induced P S Q)) hp'
    bottomEight continuous_bottomEight U ho hpu
  exact bottomEight_injOn_central.mono fun y hy ↦ hU y hy.2 hy.1.1

theorem not_regular_of_central_patch {n : ℕ} (hn : 8 < n)
    (hp : p ∈ realLocus Q)
    (hz : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → central y)
    (hb : ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary P S) :
    ¬ RegularRegion Q (induced P S Q) n :=
  fun h ↦ not_chart_of_central_patch hn hp hz hb h.chart

/-- Local obstruction at a point of the fourth real locus. The equations
must hold on the full nearby real locus, including any singular points. -/
theorem not_required_of_rowEquations
    (hp : p ∈ realLocus Q)
    (hv : Valid (bottomExt p) u v)
    (hr : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → rowEquations u v y)
    (hb : ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary P S) :
    ¬ Required 12 Q (induced P S Q) :=
  fun h ↦ not_regular_of_central_patch (by decide : 8 < 12) hp
    (eventually_central_of_rowEquations hv hr) hb h.region

/-- Given the actual component test, A.1 and P1 already fail for the parent. -/
theorem parent_not_required_of_rowEquations
    (hcomp : Component P S Q)
    (hp : p ∈ realLocus Q)
    (hv : Valid (bottomExt p) u v)
    (hr : ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → rowEquations u v y)
    (hb : ∀ᶠ y in 𝓝 p, central y → y ∈ Affine.boundary P S) :
    ¬ Required 13 P S :=
  fun h ↦ not_required_of_rowEquations hp hv hr hb (Required.descend (n := 12) h hcomp)

/-- The central plane represented by the reference two-row frame. -/
def referencePoint : Coord := centralPoint (Transversal.normalize Reach.D₀)

theorem central_referencePoint : central referencePoint := central_centralPoint _

theorem bottomExt_referencePoint :
    bottomExt referencePoint = Transversal.normalize Reach.D₀ := by
  have hd : Reach.minor (Reach.D₀ 4) (Reach.D₀ 5) ≠ 0 := by norm_num [Reach.D₀, Reach.minor]
  have he := Transversal.normalized (D := Reach.D₀) hd
  exact bottomExt_centralPoint _ he.1 he.2

theorem valid_referencePoint :
    Valid (bottomExt referencePoint) Transversal.ninth Transversal.tenth := by
  rw [bottomExt_referencePoint]
  exact Transversal.reference_valid

/-- The same point works as the external generators vary near the example. -/
theorem eventually_valid_referencePoint :
    ∀ᶠ q in 𝓝 (Transversal.ninth, Transversal.tenth), Valid (bottomExt referencePoint) q.1 q.2 :=
  Transversal.Valid.eventually (p := (Transversal.ninth, Transversal.tenth))
    (E := fun _ ↦ bottomExt referencePoint) (u := Prod.fst) (v := Prod.snd)
    valid_referencePoint continuousAt_const continuous_fst.continuousAt continuous_snd.continuousAt

end Boundary
