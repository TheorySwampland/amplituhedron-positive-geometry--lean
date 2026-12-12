/-
The scalar fraction rules adapt the calculations of the PaperLib contributors,
Copyright (c) 2026 The PaperLib contributors, Apache 2.0 (see PaperLib/LICENSE).
Source: PaperLib/Geometry/RetractRational/RegularMap.lean, commit
6fbdced1be1cb1154052f19f5ca64052e32dc819. Here one fraction is supplied on
the specified domain. No local-to-global regularity theorem is imported.
-/
import Boundary.Affine

/-!
# Real fractions and complex Zariski closure in an affine chart

A single numerator and denominator are required throughout the specified set.
No condition is imposed at a pole outside this set. Clearing the denominator
produces an equation over the reals, hence also one over the complex numbers.
-/

noncomputable section

namespace Boundary.Affine

open MvPolynomial

variable {ι : Type}

/-- A scalar coordinate presented by a single fraction on a specified domain. -/
def RatOn (S : Set (Point ι)) (f : Point ι → ℝ) : Prop :=
  ∃ p q : MvPolynomial ι ℝ, ∀ x ∈ S, eval x q ≠ 0 ∧ f x = eval x p / eval x q

namespace RatOn

variable {S T : Set (Point ι)} {f g : Point ι → ℝ}

theorem mono (hf : RatOn S f) (h : T ⊆ S) : RatOn T f := by
  obtain ⟨p, q, hpq⟩ := hf
  exact ⟨p, q, fun x hx => hpq x (h hx)⟩

theorem congr (hf : RatOn S f) (h : Set.EqOn f g S) : RatOn S g := by
  obtain ⟨p, q, hpq⟩ := hf
  exact ⟨p, q, fun x hx => ⟨(hpq x hx).1, (h hx).symm.trans (hpq x hx).2⟩⟩

theorem const (c : ℝ) : RatOn S (fun _ => c) :=
  ⟨C c, 1, fun _ _ => by simp⟩

theorem coord (i : ι) : RatOn S (fun x => x i) :=
  ⟨X i, 1, fun _ _ => by simp⟩

theorem polynomial (p : MvPolynomial ι ℝ) : RatOn S (fun x => eval x p) :=
  ⟨p, 1, fun _ _ => by simp⟩

theorem add (hf : RatOn S f) (hg : RatOn S g) : RatOn S (fun x => f x + g x) := by
  obtain ⟨a, b, h₁⟩ := hf
  obtain ⟨c, d, h₂⟩ := hg
  refine ⟨a * d + b * c, b * d, fun x hx => ?_⟩
  obtain ⟨hb, ha⟩ := h₁ x hx
  obtain ⟨hd, hc⟩ := h₂ x hx
  simp only [ha, hc, map_add, map_mul]
  exact ⟨mul_ne_zero hb hd, div_add_div _ _ hb hd⟩

theorem neg (hf : RatOn S f) : RatOn S (fun x => -f x) := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨-a, b, fun x hx => ⟨(h x hx).1, by simp only [(h x hx).2, map_neg, neg_div]⟩⟩

theorem sub (hf : RatOn S f) (hg : RatOn S g) : RatOn S (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : RatOn S f) (hg : RatOn S g) : RatOn S (fun x => f x * g x) := by
  obtain ⟨a, b, h₁⟩ := hf
  obtain ⟨c, d, h₂⟩ := hg
  refine ⟨a * c, b * d, fun x hx => ?_⟩
  obtain ⟨hb, ha⟩ := h₁ x hx
  obtain ⟨hd, hc⟩ := h₂ x hx
  simp only [ha, hc, map_mul]
  exact ⟨mul_ne_zero hb hd, div_mul_div_comm _ _ _ _⟩

theorem pow (hf : RatOn S f) (n : ℕ) : RatOn S (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem inv (hf : RatOn S f) (h : ∀ x ∈ S, f x ≠ 0) : RatOn S (fun x => (f x)⁻¹) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨b, a, fun x hx => ?_⟩
  have he := (hab x hx).2
  exact ⟨fun hz => h x hx (by rw [he, hz, zero_div]), by simp only [he, inv_div]⟩

theorem div (hf : RatOn S f) (hg : RatOn S g) (h : ∀ x ∈ S, g x ≠ 0) :
    RatOn S (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem sum {κ : Type*} (s : Finset κ) {F : Point ι → κ → ℝ}
    (hF : ∀ i ∈ s, RatOn S (fun x => F x i)) :
    RatOn S (fun x => ∑ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem prod {κ : Type*} (s : Finset κ) {F : Point ι → κ → ℝ}
    (hF : ∀ i ∈ s, RatOn S (fun x => F x i)) :
    RatOn S (fun x => ∏ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem eval_comp {κ : Type} {F : Point ι → Point κ}
    (hF : ∀ i, RatOn S (fun x => F x i)) (p : MvPolynomial κ ℝ) :
    RatOn S (fun x => eval (F x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const c
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha => simp only [map_mul, eval_X]; exact ha.mul (hF i)

theorem comp {κ : Type} {U : Set (Point κ)} {F : Point ι → Point κ}
    {g : Point κ → ℝ} (hg : RatOn U g) (hF : ∀ i, RatOn S (fun x => F x i))
    (h : Set.MapsTo F S U) : RatOn S (fun x => g (F x)) := by
  obtain ⟨p, q, he⟩ := hg
  exact ((eval_comp hF p).div (eval_comp hF q) fun x hx => (he _ (h hx)).1).congr
    fun _ hx => (he _ (h hx)).2.symm

theorem continuousOn (hf : RatOn S f) : ContinuousOn f S := by
  obtain ⟨p, q, he⟩ := hf
  have hp := MvPolynomial.continuous_eval p
  have hq := MvPolynomial.continuous_eval q
  exact (hp.continuousOn.div hq.continuousOn fun x hx => (he x hx).1).congr
    fun x hx => (he x hx).2

/-- A polynomial detecting the same zero set on the domain of the fraction. -/
theorem zero_equation (hf : RatOn S f) :
    ∃ p : Poly ι, ∀ x ∈ S, eval (cx x) p = 0 ↔ f x = 0 := by
  obtain ⟨p, q, he⟩ := hf
  refine ⟨MvPolynomial.map Complex.ofRealHom p, fun x hx => ?_⟩
  have hc : eval (cx x) (MvPolynomial.map Complex.ofRealHom p) = (eval x p : ℂ) := by
    rw [eval_map]
    exact (eval₂_comp Complex.ofRealHom x p).symm
  rw [hc, Complex.ofReal_eq_zero, (he x hx).2, div_eq_zero_iff]
  simp [(he x hx).1]

theorem eq_zero_of_mem_realLocus_of_le (hf : RatOn S f)
    {P : Variety ι} {T : Set (Point ι)} (hT : T ⊆ S) (hI : equations T ≤ P.asIdeal)
    (h : ∀ x ∈ T, f x = 0) {x : Point ι} (hx : x ∈ realLocus P) (hxS : x ∈ S) :
    f x = 0 := by
  obtain ⟨p, hp⟩ := hf.zero_equation
  have hm : p ∈ equations T := mem_equations.mpr fun y hy => (hp y (hT hy)).mpr (h y hy)
  exact (hp x hxS).mp (mem_realLocus.mp hx p (hI hm))

theorem eq_zero_of_mem_realLocus (hf : RatOn S f)
    {P : Variety ι} {T : Set (Point ι)} (hT : T ⊆ S) (hI : P.asIdeal = equations T)
    (h : ∀ x ∈ T, f x = 0) {x : Point ι} (hx : x ∈ realLocus P) (hxS : x ∈ S) :
    f x = 0 :=
  hf.eq_zero_of_mem_realLocus_of_le hT hI.ge h hx hxS

end RatOn
end Boundary.Affine
