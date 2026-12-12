import Boundary.CoreLimit
import Boundary.Normalize
import Boundary.ClosedLeaf

/-!
# Strict-core limits for the open and closed fourth wall

In the open case the fourth ratio is one and the fourth opening is strictly
positive. In the closed case the fourth ratio may vary and the opening is
identically zero. These assertions are about closures of actual frames.
Identifying the recursive component is a separate step.
-/

noncomputable section

namespace Boundary.Reach

open Set

attribute [local irreducible] Matrix.det Positive normalized

def fullRatios (x : Fin 3 → ℝ) (r : ℝ) : Fin 4 → ℝ := ![x 0, x 1, x 2, r]

theorem fullRatios_pos {x : Fin 3 → ℝ} {r : ℝ} (hx : ∀ i, 0 < x i) (hr : 0 < r) :
    ∀ i, 0 < fullRatios x r i := by
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hx 2
  · exact hr

/-- All strict frames with only the fourth opening, strictly positive. -/
def thirdFrames (M : Data) : Set Frame :=
  {Y | ∃ (a b x : Fin 4 → ℝ) (t : ℝ) (L : Chart), StrictCore a b x ∧ 0 < t ∧
      0 < L.det ∧ Y = L * (openSource a b x ![0, 0, 0, t] * M)}

/-- All strict frames with the four openings closed. -/
def fourthFrames (M : Data) : Set Frame :=
  {Y | ∃ (a b x : Fin 4 → ℝ) (L : Chart), StrictCore a b x ∧
      0 < L.det ∧ Y = L * (sparse a b x * M)}

variable {M Z : Data} {D : Columns} {W : Fin 4 → Vec} {x : Fin 3 → ℝ} {t r : ℝ}

theorem Decomposition.projected_eq
    (h : Decomposition (tailSum M 1) D W x t) :
    projected W (fullRatios x 1) t (tailSum M (fullRatios x 1 3)) = D := by
  funext i
  fin_cases i
  · exact h.col0.symm
  · exact h.col1.symm
  · exact h.col2.symm
  · exact h.col3.symm
  · exact h.col4.symm
  · exact h.col5.symm

theorem ClosedDecomposition.projected_eq
    (h : ClosedDecomposition (tailSum M r) D W x) :
    projected W (fullRatios x r) 0 (tailSum M (fullRatios x r 3)) = D := by
  funext i
  fin_cases i
  · exact h.col0.symm
  · exact h.col1.symm
  · exact h.col2.symm
  · exact h.col3.symm
  · exact h.col4.symm
  · change x 2 • W 2 + (tailSum M r 5 + 0) • W 3 = D 5
    rw [add_zero]
    exact h.col5.symm

theorem Decomposition.mem_thirdFrames_closure (hM : LeadingBasis M)
    (h : Decomposition (tailSum M 1) D W x t) :
    centerFrame D ∈ closure (thirdFrames M) := by
  have hx := fullRatios_pos h.hx zero_lt_one
  have hm := hM.center_mem_closure (W := W) h.hW hx t
  rw [h.projected_eq] at hm
  refine closure_mono ?_ hm
  rintro Y ⟨a,b,L,hs,hl,he⟩
  exact ⟨a,b,fullRatios x 1,t,L,hs,h.ht,hl,he⟩

theorem ClosedDecomposition.mem_fourthFrames_closure (hM : LeadingBasis M) (hr : 0 < r)
    (h : ClosedDecomposition (tailSum M r) D W x) :
    centerFrame D ∈ closure (fourthFrames M) := by
  have hx := fullRatios_pos h.hx hr
  have hm := hM.center_mem_closure (W := W) h.hW hx 0
  rw [h.projected_eq] at hm
  refine closure_mono ?_ hm
  rintro Y ⟨a,b,L,hs,hl,he⟩
  have hz : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by funext i; fin_cases i <;> rfl
  rw [hz, openSource_zero] at he
  exact ⟨a,b,fullRatios x r,L,hs,hl,he⟩

theorem thirdFrames_mul (N : Mat 8 8 ℝ) :
    MapsTo (fun Y : Frame => Y * N) (thirdFrames M) (thirdFrames (M * N)) := by
  rintro Y ⟨a,b,x,t,L,hs,ht,hl,rfl⟩
  refine ⟨a,b,x,t,L,hs,ht,hl,?_⟩
  change (L * (openSource a b x ![0,0,0,t] * M)) * N = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc]

theorem fourthFrames_mul (N : Mat 8 8 ℝ) :
    MapsTo (fun Y : Frame => Y * N) (fourthFrames M) (fourthFrames (M * N)) := by
  rintro Y ⟨a,b,x,L,hs,hl,rfl⟩
  refine ⟨a,b,x,L,hs,hl,?_⟩
  change (L * (sparse a b x * M)) * N = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc]

set_option maxRecDepth 4096

theorem centerFrame_mem_closure (hZ : Positive Z) (h : Reachable (externalLeaf Z) D) :
    centerFrame D ∈ closure (thirdFrames (normalized Z)) := by
  have hu : externalLeaf Z = tailSum (normalized Z) 1 := by
    funext j
    exact congrArg (fun z : ℝ => normalized Z 8 j.succ.succ + z)
      (one_mul (normalized Z 9 j.succ.succ)).symm
  rw [hu] at h
  obtain ⟨W,x,t,hd⟩ := h
  exact hd.mem_thirdFrames_closure (headBlock_normalized (n := 8) hZ)

theorem centerFrame_mem_closed_closure (hZ : Positive Z)
    (h : ClosedReachable (leafNine Z) (leafTen Z) D) :
    centerFrame D ∈ closure (fourthFrames (normalized Z)) := by
  obtain ⟨r,hr,W,x,hd⟩ := h
  have hu : leafNine Z + r • leafTen Z = tailSum (normalized Z) r := rfl
  rw [hu] at hd
  exact hd.mem_fourthFrames_closure (headBlock_normalized (n := 8) hZ) hr

theorem centerFrame_mul_mem_closure (hZ : Positive Z) (h : Reachable (externalLeaf Z) D) :
    centerFrame D * headBlock Z ∈ closure (thirdFrames Z) := by
  have hc : Continuous (fun Y : Frame => Y * headBlock Z) :=
    continuous_id.matrix_mul continuous_const
  have hm := map_mem_closure hc (centerFrame_mem_closure hZ h) (thirdFrames_mul (headBlock Z))
  rwa [normalized_mul_headBlock (n := 8) hZ] at hm

theorem centerFrame_mul_mem_closed_closure (hZ : Positive Z)
    (h : ClosedReachable (leafNine Z) (leafTen Z) D) :
    centerFrame D * headBlock Z ∈ closure (fourthFrames Z) := by
  have hc : Continuous (fun Y : Frame => Y * headBlock Z) :=
    continuous_id.matrix_mul continuous_const
  have hm := map_mem_closure hc (centerFrame_mem_closed_closure hZ h) (fourthFrames_mul (headBlock Z))
  rwa [normalized_mul_headBlock (n := 8) hZ] at hm

end Boundary.Reach
