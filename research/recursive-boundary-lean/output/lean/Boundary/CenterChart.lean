import Boundary.ReachLimit
import Boundary.Basis
import Boundary.Flatten
import Boundary.Central
import Boundary.ClosedData

/-!
# Passage of the two frame limits to the same sixteen-coordinate chart

We restrict to the nonzero pivot locus *before* using continuity of the
graph map. The closure for the positive fourth opening and that for the
zero opening have different source sets and different uses in the proof.
-/

noncomputable section

namespace Boundary

open Filter Topology Set Pivot

attribute [local irreducible] Matrix.det Positive normalized

namespace Reach

/-- Chart image of the strict three-wall family with a positive fourth opening. -/
def thirdChart (M : Data) : Set Coord :=
  {y | ∃ (a b x : Fin 4 → ℝ) (t : ℝ), StrictCore a b x ∧ 0 < t ∧
    (piv (openSource a b x ![0, 0, 0, t] * M)).det ≠ 0 ∧
    y = flatten (coord (openSource a b x ![0, 0, 0, t] * M))}

/-- Chart image of the strict four-wall family. -/
def fourthChart (M : Data) : Set Coord :=
  {y | ∃ a b x : Fin 4 → ℝ, StrictCore a b x ∧
    (piv (sparse a b x * M)).det ≠ 0 ∧ y = flatten (coord (sparse a b x * M))}

theorem centerFrame_piv_det (D : Columns) :
    (piv (centerFrame D)).det = minor (D 4) (D 5) := by
  rw [sourceDet4]
  norm_num [sourceLap, piv, pcols, centerFrame, minor] <;> ring

set_option maxHeartbeats 1000000 in
theorem centerFrame_free (D : Columns) (g : Graph) :
    free (centerFrame (frameOf D g)) =
      piv (centerFrame (frameOf D g)) * unflatten (centralGraph g) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [unflatten, Matrix.of_apply, centralGraph_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [free, fcols, piv, pcols, centerFrame, frameOf, liftCol] <;> ring

theorem centerFrame_coord {D : Columns} (hd : minor (D 4) (D 5) ≠ 0) (g : Graph) :
    flatten (coord (centerFrame (frameOf D g))) = centralGraph g := by
  have hp : (piv (centerFrame (frameOf D g))).det ≠ 0 := by
    rw [centerFrame_piv_det]
    exact hd
  rw [coord, centerFrame_free,
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hp), flatten_unflatten]

/-- Continuity is used only at the limiting frame. No hypothesis on the
image of the singular-pivot subset of `T` is needed. -/
theorem mem_chart_closure {Y : Frame} {T : Set Frame} {S : Set Coord}
    (hy : Y ∈ closure T) (hp : (piv Y).det ≠ 0)
    (ht : ∀ V ∈ T, (piv V).det ≠ 0 → flatten (coord V) ∈ S) :
    flatten (coord Y) ∈ closure S := by
  have hc : ContinuousAt (fun V => flatten (coord V)) Y :=
    ContinuousAt.comp' (x := Y) (f := coord) (g := flatten)
      continuous_flatten.continuousAt (continuousAt_coord hp)
  have he : ∀ᶠ V in 𝓝 Y, (piv V).det ≠ 0 :=
    (continuous_piv.matrix_det.continuousAt (x := Y)).eventually_ne hp
  exact mem_closure_of_frequently_of_tendsto (f := fun V => flatten (coord V)) (b := 𝓝 Y)
    (((mem_closure_iff_frequently.mp hy).and_eventually he).mono fun V h => ht V h.1 h.2) hc

variable {M : Data} {D : Columns} {g : Graph}

theorem mem_thirdChart {Y : Frame} (hy : Y ∈ thirdFrames M) (hp : (piv Y).det ≠ 0) :
    flatten (coord Y) ∈ thirdChart M := by
  obtain ⟨a,b,x,t,L,hs,ht,hl,rfl⟩ := hy
  rw [piv_mul_left, Matrix.det_mul] at hp
  rw [coord_mul_left _ _ hl.ne']
  exact ⟨a,b,x,t,hs,ht,(mul_ne_zero_iff.mp hp).2,rfl⟩

theorem mem_fourthChart {Y : Frame} (hy : Y ∈ fourthFrames M) (hp : (piv Y).det ≠ 0) :
    flatten (coord Y) ∈ fourthChart M := by
  obtain ⟨a,b,x,L,hs,hl,rfl⟩ := hy
  rw [piv_mul_left, Matrix.det_mul] at hp
  rw [coord_mul_left _ _ hl.ne']
  exact ⟨a,b,x,hs,(mul_ne_zero_iff.mp hp).2,rfl⟩

theorem centralGraph_mem_thirdChart_closure (hd : minor (D 4) (D 5) ≠ 0)
    (h : centerFrame (frameOf D g) ∈ closure (thirdFrames M)) :
    centralGraph g ∈ closure (thirdChart M) := by
  rw [← centerFrame_coord hd g]
  refine mem_chart_closure h ?_ (fun _ hy hp => mem_thirdChart hy hp)
  rw [centerFrame_piv_det]
  exact hd

theorem centralGraph_mem_fourthChart_closure (hd : minor (D 4) (D 5) ≠ 0)
    (h : centerFrame (frameOf D g) ∈ closure (fourthFrames M)) :
    centralGraph g ∈ closure (fourthChart M) := by
  rw [← centerFrame_coord hd g]
  refine mem_chart_closure h ?_ (fun _ hy hp => mem_fourthChart hy hp)
  rw [centerFrame_piv_det]
  exact hd

end Reach

open Reach

variable {Z : Data} {g : Reach.Graph}

set_option maxRecDepth 4096

theorem OpenData.mem_thirdChart_closure (h : OpenData Z g) (hZ : Positive Z) :
    centralGraph g ∈ closure (thirdChart (normalized Z)) :=
  centralGraph_mem_thirdChart_closure (D := D₀) (by rw [tail_ref]; norm_num)
    (centerFrame_mem_closure hZ h.1)

theorem ClosedData.mem_fourthChart_closure (h : ClosedData Z g) (hZ : Positive Z) :
    centralGraph g ∈ closure (fourthChart (normalized Z)) :=
  centralGraph_mem_fourthChart_closure (D := D₁) (by rw [Closed.tail_ref]; norm_num)
    (centerFrame_mem_closed_closure hZ h)

end Boundary
