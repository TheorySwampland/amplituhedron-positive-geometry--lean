import Boundary.FourStep
import Boundary.RowFamily
import Boundary.FamilyChart
import Boundary.RowOrthant

/-!
# Applying the real recursion to the amplituhedron in the 1278 chart

The data in this module are already in the coordinates of their first eight
rows. The image is defined using actual row spaces of all full-rank
nonnegative source frames, not just the sparse family.
-/

noncomputable section

namespace Boundary.Pivot

open Set Filter Topology Affine FourStep

attribute [local irreducible] Positive Matrix.det

def region (M : Data) : Set Coord :=
  {y | ∃ C : Source, SourceFrame C ∧ rowSpace (C * M) = rowSpace (lift (unflatten y))}

def InBasis (M : Data) : Prop :=
  M.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1

theorem opening_mem (i : Fin 4) : (i, opening i) ∈ walls := by
  fin_cases i <;> decide

theorem nonnegOn_walls {u : Coord} :
    nonnegOn walls u ↔ ∀ i, 0 ≤ unflatten u i (opening i) := by
  constructor
  · exact fun h i => h _ (opening_mem i)
  · intro h i hi
    simp only [walls, third, second, first, Finset.mem_insert, Finset.notMem_empty, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h 3
    · exact h 2
    · exact h 1
    · exact h 0

theorem zero_walls {u : Coord} :
    u ∈ slice (flatten corner) walls ↔ ∀ i, unflatten u i (opening i) = 0 := by
  constructor
  · intro h i
    exact (h _ (opening_mem i)).trans (corner_zero i)
  · intro h i hi
    simp only [walls, third, second, first, Finset.mem_insert, Finset.notMem_empty, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact (h 3).trans (corner_zero 3).symm
    · exact (h 2).trans (corner_zero 2).symm
    · exact (h 1).trans (corner_zero 1).symm
    · exact (h 0).trans (corner_zero 0).symm

theorem slice_third {u : Chart} (h : ∀ i : Fin 4, i < 3 → u i (opening i) = 0) :
    flatten u ∈ slice (flatten corner) third := by
  intro j hj
  simp only [third, second, first, Finset.mem_insert, Finset.notMem_empty, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact (h 2 (by decide)).trans (corner_zero 2).symm
  · exact (h 1 (by decide)).trans (corner_zero 1).symm
  · exact (h 0 (by decide)).trans (corner_zero 0).symm

variable {M : Data}

/-- Signed parameters are allowed in the zone. The good domain is open, and
all strict nonnegative points, including the corner, belong to it. -/
def window (hM : Positive M) (hI : InBasis M) : Window Idx where
  chart := (rowFamily M).bichart
  zone := (rowFamily M).coordEquiv.source ∩ unflatten ⁻¹' strict
  isOpen_zone := (rowFamily M).coordEquiv.open_source.inter
    (isOpen_strict.preimage continuous_unflatten)
  subset := inter_subset_left
  base := flatten corner
  at_base := ⟨rowFamily_good hM hI corner_mem_strict (fun i => (corner_zero i).ge),
    corner_mem_strict⟩

theorem window_map (hM : Positive M) (hI : InBasis M) (u : Coord) :
    (window hM hI).e u = flatten (coord (rowSource (unflatten u) * M)) := by
  change flatten ((rowFamily M).forward (unflatten u)) = _
  rw [rowFamily_forward]

theorem actual_orthant (hM : Positive M) (hI : InBasis M) :
    Orthant (window hM hI) walls (region M) := by
  constructor
  · intro j hj
    have : (0 : Coord) ∈ slice (flatten corner) walls :=
      zero_walls.mpr fun _ => rfl
    exact (this j hj).symm
  · intro u hu ht
    have hpos := rowSource_image_iff hM hI (u := unflatten u) hu.2
      (nonnegOn_walls.mp ht)
    filter_upwards [(continuous_unflatten.tendsto u).eventually hpos] with v hv
    rw [window_map, nonnegOn_walls]
    exact hv

theorem param_in_zone (hM : Positive M) (hI : InBasis M)
    {a b x t : Fin 4 → ℝ} (hc : StrictCore a b x) (ht : ∀ i, 0 ≤ t i) :
    flatten (param a b x t) ∈ (window hM hI).zone :=
  ⟨rowFamily_good hM hI (param_mem_strict hc t)
    (fun i => (param_opening_nonneg_iff hc t i).mpr (ht i)), param_mem_strict hc t⟩

theorem actual_map (hM : Positive M) (hI : InBasis M)
    {a b x : Fin 4 → ℝ} (hc : StrictCore a b x) (t : Fin 4 → ℝ) :
    (window hM hI).e (flatten (param a b x t)) =
      flatten (coord (openSource a b x t * M)) := by
  rw [window_map, unflatten_flatten, coord_openSource_param M hc.hx]

theorem third_locus (hM : Positive M) (hI : InBasis M)
    (v : Chart) (hv : (rowFamily M).Good v)
    (ht : ∀ i : Fin 4, i < 3 → v i (opening i) = 0) :
    flatten ((rowFamily M).forward v) ∈ realLocus ((window hM hI).face third) :=
  (window hM hI).face_mem_of_source (u := flatten v) hv (slice_third ht)

theorem third_region (hM : Positive M) (hI : InBasis M)
    (chain : Chain (window hM hI) (region M))
    {a b x : Fin 4 → ℝ} {r : ℝ} (hc : StrictCore a b x) (hr : 0 < r) :
    flatten (coord (openSource a b x ![0, 0, 0, r] * M)) ∈ S₃ (window hM hI) (region M) := by
  let t : Fin 4 → ℝ := ![0, 0, 0, r]
  have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> simp [t, hr.le]
  rw [← actual_map hM hI hc]
  refine chain.thirdPatch.contains _ (param_in_zone hM hI hc ht) (slice_third ?_)
    (nonnegOn_walls.mpr fun i => (param_opening_nonneg_iff hc t i).mpr (ht i))
  intro i hi
  apply (param_opening_zero_iff hc t i).mpr
  fin_cases i <;> first | rfl | exact False.elim ((lt_irrefl _) hi)

/-- Identification of the fourth patch with the unperturbed sparse family.
No other component of the four-bracket intersection is included by definition. -/
theorem fourth_patch (hM : Positive M) (hI : InBasis M) {y : Coord} :
    y ∈ (window hM hI).patch walls ↔
      ∃ a b x : Fin 4 → ℝ, StrictCore a b x ∧ (piv (sparse a b x * M)).det ≠ 0 ∧
        y = flatten (coord (sparse a b x * M)) := by
  constructor
  · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
    let u := unflatten v
    have hu : u ∈ strict := hv.2
    have hc : StrictCore (getA u) (getB u) (getX u) := hu
    have ht : getT u = 0 := funext fun i => (getT_eq_zero_iff hu i).mpr
      (zero_walls.mp hs i)
    have hscale : sparse (getA u) (getB u) (getX u) = scale (getX u) * rowSource u := by
      simpa only [ht, openSource_zero] using openSource_get hu
    have hd : (piv (rowSource u * M)).det ≠ 0 := by
      have hgood : (rowFamily M).Good u := hv.1
      exact ((rowFamily_good_iff M u).mp hgood).1
    refine ⟨_, _, _, hc, ?_, ?_⟩
    · rw [hscale, Matrix.mul_assoc, piv_mul_left, Matrix.det_mul]
      exact mul_ne_zero (scale_det_pos hc.hx).ne' hd
    · rw [window_map, hscale, Matrix.mul_assoc, coord_mul_left _ _ (scale_det_pos hc.hx).ne'] <;> rfl
  · rintro ⟨a, b, x, hc, _, rfl⟩
    refine ⟨flatten (param a b x 0), ⟨param_in_zone hM hI hc (fun _ => le_rfl),
      zero_walls.mpr (fun i => (param_opening_zero_iff hc 0 i).mpr rfl)⟩, ?_⟩
    rw [actual_map hM hI hc, openSource_zero]

end Boundary.Pivot
