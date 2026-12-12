import Boundary.CoreLimit

noncomputable section

namespace Boundary.Reach

open Filter Topology

variable {W : Fin 4 → Vec} {x : Fin 4 → ℝ} {M : Data}

private theorem path_left_inverse (B : Chart) (h : 0 < B.det) :
    ∃ A : Chart, 0 < A.det ∧ A * B = 1 := by
  refine ⟨B⁻¹, ?_, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.ne')⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_pos.mpr h

/-- The endpoint retains a positive ordered maximal minor even though its
four-leaf minor has vanished. The identity in fact holds along the entire path. -/
theorem sourcePath_denom (W : Fin 4 → Vec) (x : Fin 4 → ℝ) (t ε : ℝ) :
    ((sourcePath W x t ε).submatrix id denomCols).det =
      minor (W 1) (W 2) * minor (W 2) (W 3) ^ 2 := by
  rw [sourceDet4]
  norm_num [sourceLap, sourcePath, denomCols, circuit, minor] <;> ring

private theorem nonnegative_left_mul {C : Source} {L : Chart}
    (hL : 0 < L.det) (hC : Nonnegative C) : Nonnegative (L * C) := by
  intro T hT
  change 0 ≤ (L * C.submatrix id T).det
  rw [Matrix.det_mul]
  exact mul_nonneg hL.le (hC T hT)

/-- The limiting source frame is itself nonnegative and of full row rank. -/
theorem sourcePath_zero_sourceFrame (hW : PositiveWeights W) (hx : ∀ i, 0 < x i)
    {t : ℝ} (ht : 0 ≤ t) : SourceFrame (sourcePath W x t 0) := by
  refine ⟨?_, denomCols, denomCols_strictMono, ?_⟩
  · intro T hT
    have hc := ((continuous_sourcePath W x t).matrix_submatrix id T).matrix_det
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (hc.continuousWithinAt.tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    have he' : 0 < ε := he
    rw [sourcePath_eq W x t he'.ne']
    have ho : ∀ i : Fin 4, 0 ≤ (![0,0,0,t] : Fin 4 → ℝ) i := by
      intro i
      fin_cases i <;> first | exact le_rfl | exact ht
    exact nonnegative_left_mul (hW.det_rowScale he')
      (openSource_nonnegative (hW.strictCore hx he') ho) T hT
  · rw [sourcePath_denom]
    exact mul_pos (hW 1 2 (by decide)) (pow_pos (hW 2 3 (by decide)) 2)

/-- Direct positive-determinant lift of the endpoint, in addition to
the approximation by strict cores proved above. -/
theorem LeadingBasis.center_has_source (hM : LeadingBasis M)
    (hW : PositiveWeights W) (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (C : Source) (L : Chart), SourceFrame C ∧ 0 < L.det ∧
      centerFrame (projected W x t (tailSum M (x 3))) = L * (C * M) := by
  obtain ⟨A, hA, hAB⟩ :=
    path_left_inverse _ (hW.det_basisFactor (sourcePath W x t 0 * M))
  refine ⟨sourcePath W x t 0, A, sourcePath_zero_sourceFrame hW hx ht, hA, ?_⟩
  rw [hM.endpoint, ← Matrix.mul_assoc, hAB, Matrix.one_mul]

end Boundary.Reach

#check @Boundary.Reach.sourcePath_zero_sourceFrame
#print axioms Boundary.Reach.sourcePath_zero_sourceFrame
#check @Boundary.Reach.LeadingBasis.center_has_source
#print axioms Boundary.Reach.LeadingBasis.center_has_source

namespace Boundary

/-- The cross products in the chart are precisely the manuscript's strict
decrease condition, under the stated positivity of all components. -/
theorem strictCore_iff_ratio (a b x : Fin 4 → ℝ) :
    StrictCore a b x ↔ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ i, 0 < x i) ∧ StrictAnti (fun i => b i / a i) := by
  constructor
  · intro h
    refine ⟨h.ha, h.hb, h.hx, ?_⟩
    intro i j hij
    rw [div_lt_div_iff₀ (h.ha j) (h.ha i), mul_comm (b j)]
    exact sub_pos.mp (h.hcross i j hij)
  · rintro ⟨ha,hb,hx,hdec⟩
    refine ⟨ha,hb,hx,?_⟩
    intro i j hij
    rw [sub_pos, mul_comm (a i)]
    exact (div_lt_div_iff₀ (ha j) (ha i)).mp (hdec hij)

#check @Boundary.strictCore_iff_ratio
#print axioms Boundary.strictCore_iff_ratio

end Boundary
