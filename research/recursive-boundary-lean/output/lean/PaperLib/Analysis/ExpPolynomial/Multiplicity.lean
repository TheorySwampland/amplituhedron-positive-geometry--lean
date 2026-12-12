/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified by Lacia for this project. Source excerpts and division into
smaller modules are recorded in ORIGIN. See ../../LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Exponential polynomials -/

section ExpPoly

/-- A real exponential polynomial $t \mapsto \sum_{i : \mathrm{Fin}\, m} c_i e^{\lambda_i t}$. -/
@[expose] noncomputable def expPoly {m : ℕ} (c lam : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, c i * exp (lam i * t)

/-- Unfolding identity for `PaperLib.Real.expPoly`. -/
theorem expPoly_def {m : ℕ} (c lam : Fin m → ℝ) (t : ℝ) :
    expPoly c lam t = ∑ i : Fin m, c i * exp (lam i * t) := rfl

@[simp]
theorem expPoly_zero_dim (c lam : Fin 0 → ℝ) (t : ℝ) : expPoly c lam t = 0 := by
  simp [expPoly_def]

@[simp]
theorem expPoly_zero_coeff {m : ℕ} (lam : Fin m → ℝ) (t : ℝ) :
    expPoly (0 : Fin m → ℝ) lam t = 0 := by
  simp [expPoly_def]

/-- Every real exponential polynomial is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_expPoly {m : ℕ} (c lam : Fin m → ℝ) :
    ContDiff ℝ ⊤ (expPoly c lam) := by
  change ContDiff ℝ ⊤ fun t ↦ ∑ i : Fin m, c i * exp (lam i * t)
  exact ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Every real exponential polynomial is differentiable on $\mathbb{R}$. -/
theorem differentiable_expPoly {m : ℕ} (c lam : Fin m → ℝ) :
    Differentiable ℝ (expPoly c lam) :=
  (contDiff_expPoly c lam).differentiable (by simp)

/-- Pointwise derivative of a real exponential polynomial. -/
theorem hasDerivAt_expPoly {m : ℕ} (c lam : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (expPoly c lam) (expPoly (fun i ↦ c i * lam i) lam t) t := by
  change HasDerivAt (fun s ↦ ∑ i : Fin m, c i * exp (lam i * s))
    (∑ i : Fin m, c i * lam i * exp (lam i * t)) t
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h1 : HasDerivAt (fun s ↦ lam i * s) (lam i) t := by
    simpa using (hasDerivAt_id t).const_mul (lam i)
  convert h1.exp.const_mul (c i) using 1
  ring

/-- Derivative formula for `PaperLib.Real.expPoly`. -/
theorem deriv_expPoly {m : ℕ} (c lam : Fin m → ℝ) :
    deriv (expPoly c lam) = expPoly (fun i ↦ c i * lam i) lam := by
  ext t; exact (hasDerivAt_expPoly c lam t).deriv

/-- Iterated derivative formula for `PaperLib.Real.expPoly`. -/
theorem iteratedDeriv_expPoly {m : ℕ} (c lam : Fin m → ℝ) (k : ℕ) :
    iteratedDeriv k (expPoly c lam) = expPoly (fun i ↦ c i * lam i ^ k) lam := by
  induction k generalizing c with
  | zero => ext t; simp [expPoly_def]
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_expPoly, ih]
    ext t; simp only [expPoly_def]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Multiplying an exponential polynomial by $e^{\mu t}$ shifts all exponents by $\mu$. -/
theorem exp_mul_expPoly {m : ℕ} (c lam : Fin m → ℝ) (μ t : ℝ) :
    exp (μ * t) * expPoly c lam t = expPoly c (fun i ↦ lam i + μ) t := by
  simp only [expPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show exp (μ * t) * (c i * exp (lam i * t)) =
      c i * (exp (lam i * t) * exp (μ * t)) by ring, ← exp_add]
  congr 2; ring

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- When the exponents are strictly increasing and $i_0$ is the top nonzero coefficient index,
scaling by $e^{-\lambda_{i_0} t}$ isolates the leading coefficient $c_{i_0}$ as $t \to +\infty$. -/
theorem expPoly_tendsto_atTop_scaled {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) {i₀ : Fin m} (hmax : ∀ i, i₀ < i → c i = 0) :
    Filter.Tendsto (fun t ↦ exp (-lam i₀ * t) * expPoly c lam t)
      Filter.atTop (nhds (c i₀)) := by
  have heq : (fun t ↦ exp (-lam i₀ * t) * expPoly c lam t) =
      fun t ↦ ∑ i : Fin m, c i * exp ((lam i - lam i₀) * t) := by
    ext t; rw [exp_mul_expPoly, expPoly_def]
    exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
  rw [heq, show c i₀ = ∑ i : Fin m, if i = i₀ then c i₀ else 0 by simp]
  refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi; simp
  · simp only [hi, ↓reduceIte]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hlin : Filter.Tendsto (fun t ↦ (lam i - lam i₀) * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (sub_neg.mpr (hlam hlt)) Filter.tendsto_id
      simpa using (tendsto_exp_atBot.comp hlin).const_mul (c i)
    · rw [hmax i hgt]; simp

/-- Leading-term sign dominance as $t \to +\infty$: for strictly increasing exponents and top
nonzero index $i_0$, $c_{i_0} \cdot \mathrm{expPoly}(c, \lambda)(t) > 0$ for sufficiently large
$t$. -/
theorem expPoly_tendsto_atTop_sign {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) {i₀ : Fin m} (hc₀ : c i₀ ≠ 0) (hmax : ∀ i, i₀ < i → c i = 0) :
    ∀ᶠ t in Filter.atTop, 0 < c i₀ * expPoly c lam t := by
  have htend := (expPoly_tendsto_atTop_scaled hlam hmax).const_mul (c i₀)
  refine (htend.eventually (lt_mem_nhds (mul_self_pos.mpr hc₀))).mono fun t ht ↦ ?_
  exact pos_of_mul_pos_right (by linarith : 0 < exp (-lam i₀ * t) * (c i₀ * expPoly c lam t))
    (exp_pos (-lam i₀ * t)).le

end ExpPoly

/-! ### Zero multiplicity and Rolle's theorem -/

section ZeroMultiplicity

/-- A function $f : \mathbb{R} \to \mathbb{R}$ has zero multiplicity at least $k$ at $x$ if
its iterated derivatives of orders $0, 1, \dots, k - 1$ vanish at $x$. -/
@[expose] def HasZeroMultiplicityAt (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : Prop :=
  ∀ j < k, iteratedDeriv j f x = 0

/-- Unfolding equivalence for `PaperLib.Real.HasZeroMultiplicityAt`. -/
theorem hasZeroMultiplicityAt_def (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt f x k ↔ ∀ j < k, iteratedDeriv j f x = 0 := Iff.rfl

@[simp]
theorem hasZeroMultiplicityAt_zero (f : ℝ → ℝ) (x : ℝ) :
    HasZeroMultiplicityAt f x 0 := fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

/-- Zero multiplicity at least $1$ at $x$ is equivalent to $f(x) = 0$. -/
theorem hasZeroMultiplicityAt_one_iff (f : ℝ → ℝ) (x : ℝ) :
    HasZeroMultiplicityAt f x 1 ↔ f x = 0 := by
  refine ⟨fun h ↦ by simpa using h 0 Nat.zero_lt_one, fun h j hj ↦ ?_⟩
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0; simpa using h

/-- Monotonicity of zero multiplicity in the order $k$. -/
theorem HasZeroMultiplicityAt.mono {f : ℝ → ℝ} {x : ℝ} {k₁ k₂ : ℕ}
    (h : HasZeroMultiplicityAt f x k₂) (hle : k₁ ≤ k₂) :
    HasZeroMultiplicityAt f x k₁ :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hle)

/-- A function with zero multiplicity at least $1$ at $x$ vanishes at $x$. -/
theorem HasZeroMultiplicityAt.apply_eq_zero {f : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (h : HasZeroMultiplicityAt f x k) (hk : 1 ≤ k) : f x = 0 :=
  (hasZeroMultiplicityAt_one_iff f x).mp (h.mono hk)

/-- Differentiating lowers the zero multiplicity by $1$. -/
theorem HasZeroMultiplicityAt.deriv {f : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (h : HasZeroMultiplicityAt f x (k + 1)) :
    HasZeroMultiplicityAt (deriv f) x k := fun j hj ↦ by
  rw [← iteratedDeriv_succ']; exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem hasZeroMultiplicityAt_exp_mul_of {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (μ x : ℝ) {k : ℕ} (h : HasZeroMultiplicityAt f x k) :
    HasZeroMultiplicityAt (fun t ↦ exp (μ * t) * f t) x k := by
  intro j hj
  have hge : ContDiffAt ℝ j (fun t ↦ exp (μ * t)) x :=
    (contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le le_top
  rw [show (fun t ↦ exp (μ * t) * f t) = (fun t ↦ exp (μ * t)) * f from rfl,
    iteratedDeriv_mul hge (hf.contDiffAt.of_le le_top)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [h (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj), mul_zero]

/-- Multiplying a smooth function by $e^{\mu t}$ preserves zero multiplicity at every point. -/
theorem hasZeroMultiplicityAt_exp_mul_iff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (μ x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt (fun t ↦ exp (μ * t) * f t) x k ↔
      HasZeroMultiplicityAt f x k := by
  refine ⟨fun h ↦ ?_, hasZeroMultiplicityAt_exp_mul_of hf μ x⟩
  have hcd : ContDiff ℝ ⊤ (fun t ↦ exp (μ * t) * f t) :=
    (contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hf
  have hback := hasZeroMultiplicityAt_exp_mul_of hcd (-μ) x h
  have hsimp : (fun t ↦ exp (-μ * t) * (exp (μ * t) * f t)) = f := by
    ext t; rw [← mul_assoc, ← exp_add]; simp
  rwa [hsimp] at hback

private theorem exists_finset_zeroMultiplicity_deriv_le_max {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) :
    ∀ n : ℕ, ∀ (S : Finset ℝ) (hS : S.Nonempty) (_ : S.card = n) (m : ℝ → ℕ),
      (∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt f x (m x)) →
      ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
        (∀ y ∈ S', y ≤ S.max' hS ∧ 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv f) y (m' y)) ∧
        ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  intro n
  induction n with
  | zero => intro S hS hcard; exact (hS.ne_empty (Finset.card_eq_zero.mp hcard)).elim
  | succ n ih =>
    intro S hS hcard m hm
    classical
    let b := S.max' hS
    have hb_mem : b ∈ S := Finset.max'_mem S hS
    have hmb1_le : 1 ≤ m b := (hm b hb_mem).1
    have hmb_z : HasZeroMultiplicityAt f b (m b) := (hm b hb_mem).2
    let T := S.erase b
    have hT_card : T.card = n := by simpa [T, hcard] using Finset.card_erase_of_mem hb_mem
    have hsum_split : ∑ x ∈ S, m x = m b + ∑ x ∈ T, m x := (Finset.add_sum_erase S m hb_mem).symm
    by_cases hT : T.Nonempty
    · let a := T.max' hT
      have ha_T : a ∈ T := Finset.max'_mem T hT
      have ha_S : a ∈ S := Finset.mem_of_mem_erase ha_T
      have hab : a < b :=
        lt_of_le_of_ne (Finset.le_max' S a ha_S) (Finset.ne_of_mem_erase ha_T)
      obtain ⟨S₀', m₀', hS₀', hsum₀⟩ := ih T hT hT_card m
        fun x hx ↦ hm x (Finset.mem_of_mem_erase hx)
      obtain ⟨c, hc_Ioo, hdfc⟩ := exists_deriv_eq_zero hab hf.continuous.continuousOn
        (((hm a ha_S).2.apply_eq_zero (hm a ha_S).1).trans (hmb_z.apply_eq_zero hmb1_le).symm)
      have hc_not : c ∉ S₀' := fun h ↦ not_le_of_gt hc_Ioo.1 (hS₀' c h).1
      have hb_not : b ∉ S₀' := fun h ↦ not_le_of_gt hab (hS₀' b h).1
      have hcb : c ≠ b := ne_of_lt hc_Ioo.2
      by_cases hmb1 : m b = 1
      · let m' : ℝ → ℕ := fun y ↦ if y = c then 1 else m₀' y
        refine ⟨insert c S₀', m', fun y hy ↦ ?_, ?_⟩
        · by_cases hyc : y = c
          · rw [hyc]; exact ⟨hc_Ioo.2.le, by simp [m'],
              by simpa [m', hasZeroMultiplicityAt_one_iff] using hdfc⟩
          · have hy₀ := (Finset.mem_insert.mp hy).resolve_left hyc
            simpa [m', hyc] using ⟨(hS₀' y hy₀).1.trans hab.le, (hS₀' y hy₀).2⟩
        · have hsum' : ∑ y ∈ insert c S₀', m' y = 1 + ∑ y ∈ S₀', m₀' y := by
            rw [Finset.sum_insert hc_not]; simp only [m', ↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun y hy ↦ by simp [show y ≠ c from fun h ↦ hc_not (h ▸ hy)]
          omega
      · let m' : ℝ → ℕ := fun y ↦ if y = b then m b - 1 else if y = c then 1 else m₀' y
        have hb_not_ins : b ∉ insert c S₀' := by simp [hcb.symm, hb_not]
        refine ⟨insert b (insert c S₀'), m', fun y hy ↦ ?_, ?_⟩
        · by_cases hyb : y = b
          · rw [hyb]; have hmb_eq : m b - 1 + 1 = m b := by omega
            refine ⟨le_rfl, by simp only [m', ↓reduceIte]; omega, ?_⟩
            simpa [m'] using (hmb_eq ▸ hmb_z : HasZeroMultiplicityAt f b (m b - 1 + 1)).deriv
          · have hy1 := (Finset.mem_insert.mp hy).resolve_left hyb
            by_cases hyc : y = c
            · rw [hyc]; exact ⟨hc_Ioo.2.le, by simp [m', hcb],
                by simpa [m', hcb, hasZeroMultiplicityAt_one_iff] using hdfc⟩
            · have hy₀ := (Finset.mem_insert.mp hy1).resolve_left hyc
              simpa [m', hyb, hyc] using ⟨(hS₀' y hy₀).1.trans hab.le, (hS₀' y hy₀).2⟩
        · have hsum' : ∑ y ∈ insert b (insert c S₀'), m' y =
              (m b - 1) + 1 + ∑ y ∈ S₀', m₀' y := by
            rw [Finset.sum_insert hb_not_ins, Finset.sum_insert hc_not]
            simp only [m', ↓reduceIte, hcb]
            have hrest : ∑ y ∈ S₀', (if y = b then m b - 1 else if y = c then 1 else m₀' y) =
                ∑ y ∈ S₀', m₀' y :=
              Finset.sum_congr rfl fun y hy ↦ by
                simp [show y ≠ b from fun h ↦ hb_not (h ▸ hy),
                  show y ≠ c from fun h ↦ hc_not (h ▸ hy)]
            rw [hrest]; omega
          omega
    · have hsum_b : ∑ x ∈ S, m x = m b := by
        rw [hsum_split, Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, add_zero]
      by_cases hmb1 : m b = 1
      · exact ⟨∅, fun _ ↦ 0, fun y hy ↦ (Finset.notMem_empty y hy).elim, by simp [hsum_b, hmb1]⟩
      · refine ⟨{b}, fun _ ↦ m b - 1, fun y hy ↦ ?_, by rw [hsum_b, Finset.sum_singleton]; omega⟩
        rw [Finset.mem_singleton.mp hy]
        have hmb_eq : m b - 1 + 1 = m b := by omega
        exact ⟨le_rfl, by dsimp; omega,
          (hmb_eq ▸ hmb_z : HasZeroMultiplicityAt f b (m b - 1 + 1)).deriv⟩

/-- **Rolle's theorem with multiplicities**: if a smooth function $f : \mathbb{R} \to \mathbb{R}$
has zeros on a nonempty finite set $S$ with multiplicities $m(x) \ge 1$, then $f'$ has zeros on
a finite set $S'$ with multiplicities $m'(y) \ge 1$ satisfying
$\sum_{x \in S} m(x) \le \sum_{y \in S'} m'(y) + 1$. -/
theorem exists_finset_zeroMultiplicity_deriv_of_contDiff {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) {S : Finset ℝ} (hS : S.Nonempty) {m : ℝ → ℕ}
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt f x (m x)) :
    ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
      (∀ y ∈ S', 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv f) y (m' y)) ∧
      ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  obtain ⟨S', m', hS', hsum⟩ :=
    exists_finset_zeroMultiplicity_deriv_le_max hf S.card S hS rfl m hm
  exact ⟨S', m', fun y hy ↦ (hS' y hy).2, hsum⟩

end ZeroMultiplicity

end PaperLib.Real
