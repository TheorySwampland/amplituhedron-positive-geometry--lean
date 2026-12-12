import Boundary.PivotTest
import Boundary.Flatten
import Mathlib.Topology.ContinuousOn
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The pivot chart in the quotient topology of real frames

The ambient Grassmannian here consists of all four-dimensional real
subspaces of the real eight-space. Its topology is coinduced by taking
the row space of a full frame. A basis of each subspace gives surjectivity.
The canonical representative is an open embedding for this topology.
-/

noncomputable section

open Matrix Set Filter Topology

namespace Boundary.Pivot

attribute [local irreducible] Matrix.det Matrix.inv

/-- An actual four-plane in the original real ambient vector space. -/
@[ext] structure Plane where
  space : Submodule ℝ (Fin 8 → ℝ)
  dimension : Module.finrank ℝ space = 4

abbrev FullFrame := {Y : Frame // Module.finrank ℝ (rowSpace Y) = 4}

def plane (Y : FullFrame) : Plane := ⟨rowSpace Y.1, Y.2⟩

instance : TopologicalSpace Plane := TopologicalSpace.coinduced plane inferInstance

theorem plane_surjective : Function.Surjective plane := by
  intro V
  let e := Module.finBasisOfFinrankEq ℝ V.space V.dimension
  let Y : Frame := Matrix.of fun i => (e i).val
  have h : rowSpace Y = V.space := by
    have he := congrArg (Submodule.map V.space.subtype) e.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at he
    exact he
  refine ⟨⟨Y, ?_⟩, ?_⟩
  · rw [h, V.dimension]
  · exact Plane.ext h

theorem plane_quotient : IsQuotientMap plane :=
  ⟨⟨rfl⟩, plane_surjective⟩

theorem lift_original_rank (y : Chart) (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    Module.finrank ℝ (rowSpace (lift y * B)) = 4 := by
  rw [rowSpace, Matrix.finrank_span_range_row,
    Matrix.rank_mul_eq_left_of_det_ne_zero B (lift y) h, ← Matrix.finrank_span_range_row]
  exact rowSpace_lift_finrank y

/-- The graph chart in an arbitrary ambient basis. -/
def graphPlane (B : Mat 8 8 ℝ) (h : B.det ≠ 0) (y : Chart) : Plane :=
  plane ⟨lift y * B, lift_original_rank y B h⟩

theorem continuous_graphPlane (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    Continuous (graphPlane B h) := by
  have hc : Continuous (fun y : Chart => lift y * B) :=
    continuous_lift.matrix_mul continuous_const
  exact plane_quotient.continuous.comp
    (hc.subtype_mk (fun y => lift_original_rank y B h))

theorem graphPlane_injective (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    Function.Injective (graphPlane B h) := by
  intro y z he
  have ht : rowSpace (lift y * B) = rowSpace (lift z * B) := congrArg Plane.space he
  have hu := rowSpace_mul_right ht B⁻¹
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h),
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)] at hu
  exact rowSpace_lift_injective hu

theorem chart_frame_eq_iff (Y : Frame) (y : Chart) (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    rowSpace Y = rowSpace (lift y * B) ↔
      (piv (Y * B⁻¹)).det ≠ 0 ∧ coord (Y * B⁻¹) = y := by
  rw [← rowSpace_eq_lift_iff]
  constructor
  · intro he
    have ht := rowSpace_mul_right he B⁻¹
    rwa [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)] at ht
  · intro he
    have ht := rowSpace_mul_right he B
    rwa [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)] at ht

theorem plane_mem_graph_image_iff (B : Mat 8 8 ℝ) (h : B.det ≠ 0)
    (S : Set Chart) (Y : FullFrame) :
    plane Y ∈ graphPlane B h '' S ↔
      (piv (Y.1 * B⁻¹)).det ≠ 0 ∧ coord (Y.1 * B⁻¹) ∈ S := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hs : rowSpace Y.1 = rowSpace (lift y * B) := congrArg Plane.space he.symm
    obtain ⟨hp, eq⟩ := (chart_frame_eq_iff _ _ _ h).mp hs
    exact ⟨hp, eq.symm ▸ hy⟩
  · rintro ⟨hp, hy⟩
    exact ⟨_, hy, Plane.ext ((chart_frame_eq_iff _ _ _ h).mpr ⟨hp, rfl⟩).symm⟩

theorem graphPlane_isOpenMap (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    IsOpenMap (graphPlane B h) := by
  intro S hs
  change IsOpen (plane ⁻¹' (graphPlane B h '' S))
  apply isOpen_iff_mem_nhds.mpr
  intro Y hY
  obtain ⟨hp, hy⟩ := (plane_mem_graph_image_iff B h S Y).mp hY
  let T : FullFrame → Frame := fun Z => Z.1 * B⁻¹
  have hc : Continuous T := continuous_subtypeVal.matrix_mul continuous_const
  have ha : ∀ᶠ Z in 𝓝 Y, (piv (T Z)).det ≠ 0 :=
    (continuous_piv.comp hc).matrix_det.continuousAt.eventually_ne hp
  have hb : ContinuousAt (fun Z => coord (T Z)) Y :=
    ContinuousAt.comp' (f := T) (g := coord) (x := Y)
      (continuousAt_coord hp) hc.continuousAt
  filter_upwards [ha, hb.preimage_mem_nhds (hs.mem_nhds hy)] with Z hZ hZ'
  exact (plane_mem_graph_image_iff B h S Z).mpr ⟨hZ, hZ'⟩

theorem graphPlane_isOpenEmbedding (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    IsOpenEmbedding (graphPlane B h) :=
  .of_continuous_injective_isOpenMap (continuous_graphPlane B h)
    (graphPlane_injective B h) (graphPlane_isOpenMap B h)

/-- Actual row-space image. A member of `Plane` already has dimension four. -/
def amplituhedron (Z : Data) : Set Plane :=
  {V | ∃ C : Source, SourceFrame C ∧ rowSpace (C * Z) = V.space}

theorem graphPlane_preimage_amplituhedron (B : Mat 8 8 ℝ) (h : B.det ≠ 0) (Z : Data) :
    graphPlane B h ⁻¹' amplituhedron Z =
      {y | ∃ C : Source, SourceFrame C ∧ rowSpace (C * (Z * B⁻¹)) = rowSpace (lift y)} := by
  ext y
  exact (original_image_chart_iff Z y B h).trans (image_chart_iff (Z * B⁻¹) y).symm

/-- Graph chart on the sixteen ambient coordinates used for affine equations. -/
def graphPoint (B : Mat 8 8 ℝ) (h : B.det ≠ 0) : Coord → Plane :=
  graphPlane B h ∘ unflatten

theorem graphPoint_isOpenEmbedding (B : Mat 8 8 ℝ) (h : B.det ≠ 0) :
    IsOpenEmbedding (graphPoint B h) :=
  (graphPlane_isOpenEmbedding B h).comp flattenHomeomorph.symm.isOpenEmbedding

theorem graphPoint_preimage_amplituhedron (B : Mat 8 8 ℝ) (h : B.det ≠ 0) (Z : Data) :
    graphPoint B h ⁻¹' amplituhedron Z =
      {x | ∃ C : Source, SourceFrame C ∧
        rowSpace (C * (Z * B⁻¹)) = rowSpace (lift (unflatten x))} := by
  ext x
  exact Set.ext_iff.mp (graphPlane_preimage_amplituhedron B h Z) (unflatten x)

theorem graphPoint_contains_central_iff (B : Mat 8 8 ℝ) (h : B.det ≠ 0) (x : Coord) :
    Submodule.span ℝ (Set.range (fun i : Fin 2 => B.row (i.castAdd 6))) ≤
      (graphPoint B h x).space ↔ central x :=
  contains_central_iff (unflatten x) B h

end Boundary.Pivot
