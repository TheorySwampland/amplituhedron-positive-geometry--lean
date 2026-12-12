import Boundary.ProductRank
import PaperLib.Analysis.ExpPolynomial.Gaussian

/-!
# Dense strict frames under a maximal-minor hypothesis

Right multiply by the Gaussian smoothing matrix. Every increasing ordered
minor of the perturbed frame is a square product with a positive external
matrix. This uses the original maximal-minor test, including zero entries
and signed lower minors.
-/

noncomputable section

namespace Boundary

open Matrix Filter Topology

attribute [local irreducible] Matrix.det

variable {k n : ℕ}

def StrictFrame (C : Mat k n ℝ) : Prop :=
  ∀ s : Fin k → Fin n, StrictMono s → 0 < (C.submatrix id s).det

theorem strictFrame_open : IsOpen {C : Mat k n ℝ | StrictFrame C} := by
  apply isOpen_iff_mem_nhds.mpr
  intro C hc
  change ∀ᶠ A in 𝓝 C, ∀ s : Fin k → Fin n, StrictMono s →
    0 < (A.submatrix id s).det
  refine eventually_all.mpr fun s => ?_
  by_cases hs : StrictMono s
  · have he : Continuous fun A : Mat k n ℝ => (A.submatrix id s).det :=
      (continuous_id.matrix_submatrix id s).matrix_det
    exact (he.continuousAt.eventually (lt_mem_nhds
      (show 0 < (C.submatrix id s).det from hc s hs))).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hs h).elim

theorem StrictFrame.source {C : Mat k n ℝ} (h : StrictFrame C) (hkn : k ≤ n) :
    SourceFrame C :=
  ⟨fun t ht => (h t ht).le, Fin.castLE hkn, fun _ _ hij => hij,
    h _ (fun _ _ hij => hij)⟩

theorem SourceFrame.smooth {C : Mat k n ℝ} (hc : SourceFrame C) {t : ℝ} (ht : 0 < t) :
    StrictFrame (C * gaussianSmoothing n t) := by
  intro s hs
  have hp : Positive ((gaussianSmoothing n t).submatrix id s) :=
    fun _ hi => gaussianSmoothing_minor_pos ht hi hs
  exact square_product_pos hc hp

theorem tendsto_smooth (C : Mat k n ℝ) :
    Tendsto (fun t => C * gaussianSmoothing n t) atTop (𝓝 C) := by
  have h : Continuous (fun A : Mat n n ℝ => C * A) :=
    continuous_const.matrix_mul continuous_id
  simpa only [Function.comp_def, Matrix.mul_one] using
    (h.tendsto _).comp (tendsto_gaussianSmoothing_atTop n)

theorem strict_dense {C : Mat k n ℝ} (hc : SourceFrame C) :
    C ∈ closure {A | StrictFrame A} :=
  mem_closure_of_tendsto (tendsto_smooth C)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht => hc.smooth ht)

end Boundary
