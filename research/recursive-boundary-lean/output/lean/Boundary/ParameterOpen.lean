import Boundary.Parameter
import Boundary.Witness

/-!
# Openness and the identification of the sparse rows

Keeping the core strict leaves a Euclidean open domain for the independent
row entries. In this domain, the original column operations are recovered up
to a diagonal matrix with positive determinant.
-/

noncomputable section

open Set Filter Topology

namespace Boundary.Pivot

variable {a b x t : Fin 4 → ℝ} {u : Chart}

set_option maxHeartbeats 800000 in
/-- Both signs of each opening are allowed in the row identity. -/
theorem openSource_eq_scale (a b x t : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    openSource a b x t = scale x * rowSource (param a b x t) := by
  have h₁ := (hx 1).ne'
  have h₃ := (hx 3).ne'
  ext i j
  rw [openSource_row, scale, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [rowSource, core, param, mul_div_cancel₀ _ h₁, mul_div_cancel₀ _ h₃] <;>
    field_simp <;> ring

theorem openSource_get (hu : u ∈ strict) :
    openSource (getA u) (getB u) (getX u) (getT u) = scale (getX u) * rowSource u := by
  rw [openSource_eq_scale _ _ _ _ (getX_pos hu), param_get hu]

private theorem entry (i j : Fin 4) : ContinuousAt (fun v : Chart => v i j) u :=
  ((continuous_id : Continuous (id : Chart → Chart)).matrix_elem i j).continuousAt

theorem continuousAt_getA (hu : u ∈ strict) : ContinuousAt getA u := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact entry 0 0
  · exact (entry 1 0).neg.div (entry 1 3) (pivot_one_pos hu).ne'
  · exact entry 2 0
  · exact (entry 3 0).neg.div (entry 3 3) (pivot_three_pos hu).ne'

theorem continuousAt_getB (hu : u ∈ strict) : ContinuousAt getB u := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact entry 0 1
  · exact (entry 1 1).neg.div (entry 1 3) (pivot_one_pos hu).ne'
  · exact entry 2 1
  · exact (entry 3 1).neg.div (entry 3 3) (pivot_three_pos hu).ne'

theorem continuousAt_getX (hu : u ∈ strict) : ContinuousAt getX u := by
  have h₁ := (pivot_one_pos hu).ne'
  have h₃ := (pivot_three_pos hu).ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (entry 0 2).sub ((entry 0 3).mul ((entry 1 2).div (entry 1 3) h₁))
  · exact continuousAt_const.div (entry 1 3) h₁
  · exact (entry 2 2).sub ((entry 2 3).mul ((entry 3 2).div (entry 3 3) h₃))
  · exact continuousAt_const.div (entry 3 3) h₃

theorem continuousAt_getT (hu : u ∈ strict) : ContinuousAt getT u := by
  have h := continuousAt_pi.mp (continuousAt_getX hu)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (entry 0 3).div (h 0) (getX_pos hu 0).ne'
  · exact (entry 1 2).div (entry 1 3) (pivot_one_pos hu).ne'
  · exact (entry 2 3).div (h 2) (getX_pos hu 2).ne'
  · exact (entry 3 2).div (entry 3 3) (pivot_three_pos hu).ne'

theorem isOpen_strict : IsOpen strict := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have hs : StrictCore (getA u) (getB u) (getX u) := hu
  have ca := continuousAt_pi.mp (continuousAt_getA hu)
  have cb := continuousAt_pi.mp (continuousAt_getB hu)
  have cx := continuousAt_pi.mp (continuousAt_getX hu)
  have ha : ∀ᶠ v in 𝓝 u, ∀ i, 0 < getA v i :=
    eventually_all.mpr fun i => (ca i).eventually (lt_mem_nhds (hs.ha i))
  have hb : ∀ᶠ v in 𝓝 u, ∀ i, 0 < getB v i :=
    eventually_all.mpr fun i => (cb i).eventually (lt_mem_nhds (hs.hb i))
  have hx : ∀ᶠ v in 𝓝 u, ∀ i, 0 < getX v i :=
    eventually_all.mpr fun i => (cx i).eventually (lt_mem_nhds (hs.hx i))
  have hcross : ∀ᶠ v in 𝓝 u, ∀ i j, i < j →
      0 < getB v i * getA v j - getA v i * getB v j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hc := ((cb i).mul (ca j)).sub ((ca i).mul (cb j))
      exact (hc.eventually (lt_mem_nhds (hs.hcross i j hij))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [ha, hb, hx, hcross] with v hvA hvB hvX hvc
  exact ⟨hvA, hvB, hvX, hvc⟩

theorem continuous_rowSource : Continuous rowSource := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rowSource] <;> first | exact continuous_const | exact (continuous_id : Continuous (id : Chart → Chart)).matrix_elem _ _

theorem continuous_param_opening (a b x : Fin 4 → ℝ) : Continuous (param a b x) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [param, div_eq_mul_inv] <;> fun_prop

end Boundary.Pivot
