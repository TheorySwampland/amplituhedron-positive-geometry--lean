import Boundary.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-! # The real Zariski-generic quantifier of Atlas 6

All rectangular entries vary independently. No quotient by changes of basis is
taken in the external parameter space.
-/

noncomputable section

open Set Filter Topology

namespace Boundary

variable {n m : ℕ}

def entries (Z : Mat n m ℝ) : Fin n × Fin m → ℝ := fun ij => Z ij.1 ij.2

/-- Complement of a common zero set of real polynomials. -/
def RealZariskiOpen (U : Set (Mat n m ℝ)) : Prop :=
  ∃ E : Set (MvPolynomial (Fin n × Fin m) ℝ),
    ∀ Z, Z ∈ U ↔ ∃ p ∈ E, MvPolynomial.eval (entries Z) p ≠ 0

theorem positive_isOpen : IsOpen {Z : Mat n m ℝ | Positive Z} := by
  rw [isOpen_iff_mem_nhds]
  intro Z hZ
  change ∀ᶠ W in 𝓝 Z, ∀ s : Fin m → Fin n, StrictMono s →
    0 < (W.submatrix s id).det
  refine eventually_all.mpr fun s => ?_
  by_cases hs : StrictMono s
  · have hc : Continuous (fun W : Mat n m ℝ => (W.submatrix s id).det) :=
      (continuous_id.matrix_submatrix s id).matrix_det
    exact (hc.continuousAt.eventually (lt_mem_nhds (show 0 < (Z.submatrix s id).det
      from hZ s hs))).mono fun W hW _ => hW
  · exact Eventually.of_forall fun _ h => (hs h).elim

/-- A polynomial vanishing on a Euclidean neighborhood vanishes everywhere. -/
theorem eval_eq_zero_of_eventually {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    {x : ι → ℝ} (h : ∀ᶠ y in 𝓝 x, MvPolynomial.eval y p = 0) (z : ι → ℝ) :
    MvPolynomial.eval z p = 0 := by
  have ha := AnalyticOnNhd.eval_mvPolynomial p
  have he : (fun y => MvPolynomial.eval y p) = (fun _ => (0 : ℝ)) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := x) h
  exact congrFun he z

/-- Every nonempty real Zariski open meets every Euclidean neighborhood. -/
theorem RealZariskiOpen.meets {U : Set (Mat n m ℝ)}
    (hU : RealZariskiOpen U) (hu : U.Nonempty) {Z : Mat n m ℝ}
    {P : Mat n m ℝ → Prop} (hP : ∀ᶠ W in 𝓝 Z, P W) :
    ∃ W ∈ U, P W := by
  obtain ⟨E, hE⟩ := hU
  obtain ⟨Z', hZ'⟩ := hu
  obtain ⟨p, hp, hne⟩ := (hE Z').mp hZ'
  by_contra! h
  apply hne
  let F : (Fin n × Fin m → ℝ) → Mat n m ℝ := fun x => Matrix.of fun i j => x (i,j)
  have hc : Continuous F := continuous_matrix fun i j => continuous_apply (i,j)
  have ht : Tendsto F (𝓝 (entries Z)) (𝓝 Z) := hc.continuousAt
  apply eval_eq_zero_of_eventually p (x := entries Z)
  filter_upwards [ht.eventually hP] with x hx
  by_contra hx'
  apply h (F x) _ hx
  exact (hE (F x)).mpr ⟨p, hp, hx'⟩

/-- The quantifier for a fixed `n,k`, independently of which property is tested. -/
def GenericPositive (P : Mat n m ℝ → Prop) : Prop :=
  ∃ U : Set (Mat n m ℝ), RealZariskiOpen U ∧ U.Nonempty ∧ ∀ Z ∈ U, Positive Z → P Z

/-- Real Zariski-generic success at every admissible size. -/
def EverySize (P : ∀ k n : ℕ, Mat n (k + 4) ℝ → Prop) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k + 4 ≤ n → GenericPositive (P k n)

theorem not_genericPositive_of_failure_near {P : Mat n m ℝ → Prop}
    {Z : Mat n m ℝ} (hZ : Positive Z) (hf : ∀ᶠ W in 𝓝 Z, ¬ P W) :
    ¬ GenericPositive P := by
  rintro ⟨U, hU, hne, hall⟩
  have hp : ∀ᶠ W in 𝓝 Z, Positive W := positive_isOpen.mem_nhds hZ
  obtain ⟨W, hW, hw, hw'⟩ := hU.meets hne (hp.and hf)
  exact hw' (hall W hW hw)

theorem not_everySize_of_failure_near {P : ∀ k n : ℕ, Mat n (k + 4) ℝ → Prop}
    {k n : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) {Z : Mat n (k + 4) ℝ} (hZ : Positive Z)
    (hf : ∀ᶠ W in 𝓝 Z, ¬ P k n W) : ¬ EverySize P := by
  intro h
  exact not_genericPositive_of_failure_near (P := P k n) hZ hf (h k n hk hn)

end Boundary
