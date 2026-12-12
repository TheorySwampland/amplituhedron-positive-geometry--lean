/-
Adapted from the PaperLib contributors, Google DeepMind formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, under Apache 2.0.
See ../../LICENSE and ORIGIN. Modified by Lacia to state the strict
inequality directly on each pair of increasing index sequences.
-/
module

public import PaperLib.Analysis.ExpPolynomial.Kernel
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Order.Filter.AtTopBot.Archimedean

public section

open Filter Topology
open scoped Matrix BigOperators

namespace Matrix

section DiagonalScaling

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

/-- Determinant of a minor of a two-sided diagonally scaled matrix. -/
theorem det_submatrix_diagonal_mul_mul_diagonal (A : Matrix ι κ R) (d₁ : ι → R) (d₂ : κ → R)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det =
      (∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b) := by
  have hsub : (diagonal d₁ * A * diagonal d₂).submatrix rows cols =
      diagonal (d₁ ∘ rows) * A.submatrix rows cols * diagonal (d₂ ∘ cols) := by
    ext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, det_mul, det_mul, det_diagonal, det_diagonal]; rfl

end DiagonalScaling

/-! ### 1. Gaussian smoothing kernel -/

section GaussianSmoothing

/-- The `m × m` Gaussian smoothing matrix with `(i, j)`-entry `exp (-t * (i - j)^2)`. -/
noncomputable def gaussianSmoothing (m : ℕ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦ Real.exp (-t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)

/-- Definitional unfolding of `Matrix.gaussianSmoothing`. -/
theorem gaussianSmoothing_def (m : ℕ) (t : ℝ) :
    gaussianSmoothing m t =
      Matrix.of fun i j : Fin m ↦ Real.exp (-t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) := by
  rfl

/-- Entrywise evaluation of `Matrix.gaussianSmoothing`. -/
@[simp, grind =]
theorem gaussianSmoothing_apply (m : ℕ) (t : ℝ) (i j : Fin m) :
    gaussianSmoothing m t i j = Real.exp (-t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) := by
  rfl

/-- A positive smoothing time makes every ordered square minor positive. -/
theorem gaussianSmoothing_minor_pos {m k : ℕ} {t : ℝ} (ht : 0 < t)
    {s r : Fin k → Fin m} (hs : StrictMono s) (hr : StrictMono r) :
    0 < ((gaussianSmoothing m t).submatrix s r).det := by
  let d : Fin m → ℝ := fun i ↦ Real.exp (-t * ((i : ℕ) : ℝ) ^ 2)
  let E : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j : Fin m ↦ Real.exp ((2 * t * ((i : ℕ) : ℝ)) * ((j : ℕ) : ℝ))
  have hfac : gaussianSmoothing m t = diagonal d * E * diagonal d := by
    ext i j
    simp only [gaussianSmoothing_apply, diagonal_mul, mul_diagonal, d, E, of_apply,
      ← Real.exp_add]
    congr 1
    ring
  rw [hfac,det_submatrix_diagonal_mul_mul_diagonal]
  have hx : StrictMono (fun i : Fin m ↦ 2 * t * ((i : ℕ) : ℝ)) := fun i j hij ↦
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by positivity)
  have hy : StrictMono (fun j : Fin m ↦ ((j : ℕ) : ℝ)) := fun i j hij ↦ Nat.cast_lt.mpr hij
  have he : 0 < (E.submatrix s r).det :=
    PaperLib.Real.det_exp_mul_pos (hx.comp hs) (hy.comp hr)
  exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) he)
    (Finset.prod_pos fun _ _ => Real.exp_pos _)

/-- As `t → +∞`, the Gaussian smoothing matrix `gaussianSmoothing m t` converges to the `m × m`
identity matrix. -/
theorem tendsto_gaussianSmoothing_atTop (m : ℕ) :
    Tendsto (gaussianSmoothing m) atTop (𝓝 (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hpi : Tendsto (fun t : ℝ ↦ fun i j : Fin m ↦ gaussianSmoothing m t i j) atTop
      (𝓝 (fun i j : Fin m ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro j
    by_cases hij : i = j
    · subst hij
      simp [gaussianSmoothing_apply]
    · rw [one_apply_ne hij]
      have hne : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij))
      have hc : 0 < (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 := sq_pos_of_ne_zero hne
      have hexp : Tendsto (fun t : ℝ ↦ -t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) atTop atBot := by
        have hmul : Tendsto (fun t : ℝ ↦ t * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) atTop atTop :=
          Filter.Tendsto.atTop_mul_const hc tendsto_id
        simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hmul
      simpa only [gaussianSmoothing_apply, Function.comp_def] using
        Real.tendsto_exp_atBot.comp hexp
  have hcont : Continuous (fun f : Fin m → Fin m → ℝ ↦ Matrix.of f) :=
    continuous_matrixOf.mpr continuous_id
  exact (hcont.tendsto _).comp hpi

end GaussianSmoothing

end Matrix
