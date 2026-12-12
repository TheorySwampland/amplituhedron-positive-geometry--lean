/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified by Lacia for this project. Source excerpts and division into
smaller modules are recorded in ORIGIN. See ../../LICENSE.
-/
module

public import PaperLib.Analysis.ExpPolynomial.Multiplicity

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Sign changes and the Laguerre shift lemma -/

section SignChanges

private noncomputable def filterNonzero : List ℝ → List ℝ
  | [] => []
  | a :: t => by classical exact if a = 0 then filterNonzero t else a :: filterNonzero t

private noncomputable def signChangesNonzero : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
      (by classical exact if a * b < 0 then 1 else 0) + signChangesNonzero (b :: t)

/-- Number of sign changes in a list of real numbers after deleting all zero entries. -/
noncomputable def listSignChanges (l : List ℝ) : ℕ :=
  signChangesNonzero (filterNonzero l)

private theorem filterNonzero_cons_zero {a : ℝ} (ha : a = 0) (t : List ℝ) :
    filterNonzero (a :: t) = filterNonzero t := by classical simp [filterNonzero, ha]

private theorem filterNonzero_cons_ne_zero {a : ℝ} (ha : a ≠ 0) (t : List ℝ) :
    filterNonzero (a :: t) = a :: filterNonzero t := by classical simp [filterNonzero, ha]

private theorem filterNonzero_append (l₁ l₂ : List ℝ) :
    filterNonzero (l₁ ++ l₂) = filterNonzero l₁ ++ filterNonzero l₂ := by
  induction l₁ with
  | nil => simp [filterNonzero]
  | cons a t ih =>
    by_cases ha : a = 0
    · simp [filterNonzero_cons_zero ha, ih]
    · simp [filterNonzero_cons_ne_zero ha, ih]

private theorem length_filterNonzero_le (l : List ℝ) : (filterNonzero l).length ≤ l.length := by
  induction l with
  | nil => simp [filterNonzero]
  | cons a t ih =>
    by_cases ha : a = 0
    · simp only [filterNonzero_cons_zero ha, List.length_cons]; omega
    · simp only [filterNonzero_cons_ne_zero ha, List.length_cons]; omega

private theorem mem_filterNonzero_iff {x : ℝ} {l : List ℝ} :
    x ∈ filterNonzero l ↔ x ∈ l ∧ x ≠ 0 := by
  induction l with
  | nil => simp [filterNonzero]
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simp [filterNonzero_cons_zero rfl, ih]; tauto
    · simp only [filterNonzero_cons_ne_zero ha, List.mem_cons, ih]
      exact ⟨by rintro (rfl | ⟨hx, hne⟩); exacts [⟨Or.inl rfl, ha⟩, ⟨Or.inr hx, hne⟩],
        by rintro ⟨rfl | hx, hne⟩; exacts [Or.inl rfl, Or.inr ⟨hx, hne⟩]⟩

private theorem signChangesNonzero_le_length_sub_one (l : List ℝ) :
    signChangesNonzero l ≤ l.length - 1 := by
  induction l with
  | nil => simp [signChangesNonzero]
  | cons a t ih =>
    cases t with
    | nil => simp [signChangesNonzero]
    | cons b r =>
      classical simp only [signChangesNonzero, List.length_cons] at ih ⊢; split_ifs <;> omega

@[simp]
theorem signChanges_nil : listSignChanges [] = 0 := by
  simp [listSignChanges, filterNonzero, signChangesNonzero]

@[simp]
theorem signChanges_singleton (a : ℝ) : listSignChanges [a] = 0 := by
  by_cases ha : a = 0
  · rw [listSignChanges, filterNonzero_cons_zero ha]; rfl
  · rw [listSignChanges, filterNonzero_cons_ne_zero ha]; rfl

/-- The number of sign changes of a list is at most `l.length - 1`. -/
theorem signChanges_le_length_sub_one (l : List ℝ) : listSignChanges l ≤ l.length - 1 :=
  (signChangesNonzero_le_length_sub_one _).trans
    (Nat.sub_le_sub_right (length_filterNonzero_le l) 1)

private theorem signChangesNonzero_eq_zero_of_mul_nonneg {l : List ℝ}
    (h : ∀ x ∈ l, ∀ y ∈ l, 0 ≤ x * y) : signChangesNonzero l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      classical
      have hnot : ¬ a * b < 0 := not_lt_of_ge (h a (by simp) b (by simp))
      have ih' := ih fun x hx y hy ↦
        h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      simp [signChangesNonzero, hnot, ih']

/-- A list of nonnegative real numbers has zero sign changes. -/
theorem listSignChanges_eq_zero_of_nonneg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) :
    listSignChanges l = 0 :=
  signChangesNonzero_eq_zero_of_mul_nonneg fun x hx y hy ↦
    mul_nonneg (hl x (mem_filterNonzero_iff.mp hx).1) (hl y (mem_filterNonzero_iff.mp hy).1)

/-- A list of nonpositive real numbers has zero sign changes. -/
theorem listSignChanges_eq_zero_of_nonpos {l : List ℝ} (hl : ∀ x ∈ l, x ≤ 0) :
    listSignChanges l = 0 :=
  signChangesNonzero_eq_zero_of_mul_nonneg fun x hx y hy ↦
    mul_nonneg_of_nonpos_of_nonpos
      (hl x (mem_filterNonzero_iff.mp hx).1) (hl y (mem_filterNonzero_iff.mp hy).1)

private theorem all_pos_or_all_neg_of_signChangesNonzero_eq_zero {l : List ℝ}
    (hne : ∀ x ∈ l, x ≠ 0) (h0 : signChangesNonzero l = 0) :
    (∀ x ∈ l, 0 < x) ∨ (∀ x ∈ l, x < 0) := by
  induction l with
  | nil => exact Or.inl fun _ h ↦ (List.not_mem_nil h).elim
  | cons a t ih =>
    cases t with
    | nil =>
      rcases lt_or_gt_of_ne (hne a (by simp)) with ha | ha
      · exact Or.inr fun x hx ↦ by rwa [List.mem_singleton.mp hx]
      · exact Or.inl fun x hx ↦ by rwa [List.mem_singleton.mp hx]
    | cons b r =>
      classical
      have h0' : (if a * b < 0 then 1 else 0) + signChangesNonzero (b :: r) = 0 := h0
      have hnot : ¬ a * b < 0 := fun hlt ↦ by simp [hlt] at h0'
      have ht0 : signChangesNonzero (b :: r) = 0 := by
        simpa only [hnot, ↓reduceIte, zero_add] using h0'
      have hab : 0 ≤ a * b := le_of_not_gt hnot
      have ha_ne : a ≠ 0 := hne a (by simp)
      rcases ih (fun x hx ↦ hne x (List.mem_cons_of_mem a hx)) ht0 with hpos | hneg
      · have ha : 0 < a := (lt_or_gt_of_ne ha_ne).resolve_left fun h ↦
          not_lt_of_ge hab (mul_neg_of_neg_of_pos h (hpos b (by simp)))
        exact Or.inl fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hpos x)
      · have ha : a < 0 := (lt_or_gt_of_ne ha_ne).resolve_right fun h ↦
          not_lt_of_ge hab (mul_neg_of_pos_of_neg h (hneg b (by simp)))
        exact Or.inr fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hneg x)

private theorem all_nonneg_or_all_nonpos_of_signChanges_eq_zero {l : List ℝ}
    (h0 : listSignChanges l = 0) : (∀ x ∈ l, 0 ≤ x) ∨ (∀ x ∈ l, x ≤ 0) := by
  rcases all_pos_or_all_neg_of_signChangesNonzero_eq_zero
      (fun x hx ↦ (mem_filterNonzero_iff.mp hx).2) h0 with hpos | hneg
  · exact Or.inl fun x hx ↦ if hx0 : x = 0 then hx0 ▸ le_rfl
      else (hpos x (mem_filterNonzero_iff.mpr ⟨hx, hx0⟩)).le
  · exact Or.inr fun x hx ↦ if hx0 : x = 0 then hx0 ▸ le_rfl
      else (hneg x (mem_filterNonzero_iff.mpr ⟨hx, hx0⟩)).le

private theorem signChangesNonzero_append_of_last_head {u v : List ℝ} {a b : ℝ}
    (hu : u.getLast? = some a) (hv : v.head? = some b) :
    signChangesNonzero (u ++ v) =
      signChangesNonzero u + (by classical exact if a * b < 0 then 1 else 0) +
        signChangesNonzero v := by
  induction u with
  | nil => simp at hu
  | cons x t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => simp at hv
      | cons y r =>
        classical
        simp only [List.getLast?_singleton, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.some.injEq] at hv
        subst hu; subst hv; simp [signChangesNonzero]
    | cons y r =>
      classical
      have hih := ih (by simpa [List.getLast?_cons_cons] using hu)
      simp only [List.cons_append, signChangesNonzero] at hih ⊢; omega

private theorem filterNonzero_forall₂_mul {σ : ℝ} {l w : List ℝ}
    (h : List.Forall₂ (fun x y ↦ ∃ s, 0 < σ * s ∧ y = x * s) l w) :
    List.Forall₂ (fun x y ↦ ∃ s, 0 < σ * s ∧ y = x * s)
      (filterNonzero l) (filterNonzero w) := by
  induction h with
  | nil => simp [filterNonzero]
  | @cons x y l' w' hxy _ ih =>
    rcases hxy with ⟨s, hs, rfl⟩
    have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
    by_cases hx : x = 0
    · subst hx; simp [filterNonzero_cons_zero rfl, ih]
    · rw [filterNonzero_cons_ne_zero hx, filterNonzero_cons_ne_zero (mul_ne_zero hx hs_ne)]
      exact List.Forall₂.cons ⟨s, hs, rfl⟩ ih

private theorem signChangesNonzero_eq_of_forall₂_mul {σ : ℝ} {u v : List ℝ}
    (h : List.Forall₂ (fun x y ↦ ∃ s, 0 < σ * s ∧ y = x * s) u v) :
    signChangesNonzero v = signChangesNonzero u := by
  induction h with
  | nil => rfl
  | @cons x₁ y₁ u' v' h1 htail ih =>
    cases htail with
    | nil => rfl
    | @cons x₂ y₂ u'' v'' h2 _ =>
      classical
      rcases h1 with ⟨s₁, hs₁, rfl⟩; rcases h2 with ⟨s₂, hs₂, rfl⟩
      have hs12 : 0 < s₁ * s₂ :=
        pos_of_mul_pos_right (by nlinarith [mul_pos hs₁ hs₂] : 0 < σ * σ * (s₁ * s₂))
          (mul_self_nonneg σ)
      have hiff : x₁ * s₁ * (x₂ * s₂) < 0 ↔ x₁ * x₂ < 0 := by
        rw [show x₁ * s₁ * (x₂ * s₂) = (x₁ * x₂) * (s₁ * s₂) by ring]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hs12⟩
      simp only [signChangesNonzero, hiff] at ih ⊢; omega

private theorem forall₂_getLast? {R : ℝ → ℝ → Prop} {u v : List ℝ} {a : ℝ}
    (h : List.Forall₂ R u v) (hu : u.getLast? = some a) :
    ∃ b, v.getLast? = some b ∧ R a b := by
  induction h with
  | nil => simp at hu
  | @cons x y u' v' hxy htail ih =>
    cases htail with
    | nil => cases hu; exact ⟨y, rfl, hxy⟩
    | @cons _ _ _ _ _ _ =>
      obtain ⟨b, hb, hr⟩ := ih (by simpa [List.getLast?_cons_cons] using hu)
      exact ⟨b, by simpa [List.getLast?_cons_cons] using hb, hr⟩

private theorem forall₂_head? {R : ℝ → ℝ → Prop} {u v : List ℝ} {a : ℝ}
    (h : List.Forall₂ R u v) (hu : u.head? = some a) :
    ∃ b, v.head? = some b ∧ R a b := by
  cases h with
  | nil => simp at hu
  | cons hxy _ => cases hu; exact ⟨_, rfl, hxy⟩

private theorem exists_split_of_signChanges_pos {l : List ℝ} (h : 0 < listSignChanges l) :
    ∃ l₁ l₂ a b, l = l₁ ++ l₂ ∧ (filterNonzero l₁).getLast? = some a ∧
      (filterNonzero l₂).head? = some b ∧ a * b < 0 := by
  induction l with
  | nil => simp [signChanges_nil] at h
  | cons x t ih =>
    by_cases hx : x = 0
    · obtain ⟨t₁, t₂, a, b, rfl, hlast, hhead, hab⟩ :=
        ih (by simpa [listSignChanges, filterNonzero_cons_zero hx] using h)
      exact ⟨x :: t₁, t₂, a, b, rfl, by simpa [filterNonzero_cons_zero hx] using hlast,
        hhead, hab⟩
    · cases hft : filterNonzero t with
      | nil =>
        simp [listSignChanges, filterNonzero_cons_ne_zero hx, hft, signChangesNonzero] at h
      | cons y r =>
        classical
        by_cases hxy : x * y < 0
        · exact ⟨[x], t, x, y, rfl,
            by rw [filterNonzero_cons_ne_zero hx]; rfl, by simp [hft], hxy⟩
        · have ht : 0 < listSignChanges t := by
            have h' : (if x * y < 0 then 1 else 0) + signChangesNonzero (y :: r) > 0 := by
              simpa [listSignChanges, filterNonzero_cons_ne_zero hx, hft, signChangesNonzero]
                using h
            simp only [hxy, ↓reduceIte, zero_add] at h'
            simpa [listSignChanges, hft] using h'
          obtain ⟨t₁, t₂, a, b, rfl, hlast, hhead, hab⟩ := ih ht
          refine ⟨x :: t₁, t₂, a, b, rfl, ?_, hhead, hab⟩
          rw [filterNonzero_cons_ne_zero hx]
          cases hft₁ : filterNonzero t₁ with
          | nil => rw [hft₁] at hlast; simp at hlast
          | cons z zs => rw [hft₁] at hlast; simpa [List.getLast?_cons_cons] using hlast

/-- **Laguerre shift lemma**: if the exponents $\lambda_0 < \dots < \lambda_{m-1}$ are strictly
increasing and $c$ has at least one sign change, then there exists $\mu \in \mathbb{R}$ avoiding
all $\lambda_i$ such that $c_i (\lambda_i - \mu)$ is not identically zero and has strictly fewer
sign changes than $c$. -/
theorem exists_shift_signChanges_lt {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hpos : 0 < listSignChanges (List.ofFn c)) :
    ∃ μ : ℝ, (∀ i, lam i ≠ μ) ∧ (∃ i, c i * (lam i - μ) ≠ 0) ∧
      listSignChanges (List.ofFn fun i ↦ c i * (lam i - μ)) < listSignChanges (List.ofFn c) := by
  obtain ⟨l₁, l₂, a, b, hsplit, hlast, hhead, hab⟩ := exists_split_of_signChanges_pos hpos
  have hl₁_ne : l₁ ≠ [] := fun h ↦ by simp [h, filterNonzero] at hlast
  have hl₂_ne : l₂ ≠ [] := fun h ↦ by simp [h, filterNonzero] at hhead
  have hlen : l₁.length + l₂.length = m := by
    simpa [List.length_append, List.length_ofFn] using (congrArg List.length hsplit).symm
  have hp_pos : 0 < l₁.length := List.length_pos_iff.mpr hl₁_ne
  have hp_lt : l₁.length < m := by have := List.length_pos_iff.mpr hl₂_ne; omega
  let p := l₁.length
  let iL : Fin m := ⟨p - 1, by omega⟩
  let iR : Fin m := ⟨p, hp_lt⟩
  have hLltR : lam iL < lam iR := hlam (by simp [Fin.lt_def, iL, iR]; omega)
  let μ := (lam iL + lam iR) / 2
  have hlt_μ : ∀ i : Fin m, i.val < p → lam i < μ := fun i hi ↦ by
    have := hlam.monotone (show i ≤ iL by simp [Fin.le_def, iL]; omega); dsimp [μ]; linarith
  have hgt_μ : ∀ i : Fin m, p ≤ i.val → μ < lam i := fun i hi ↦ by
    have := hlam.monotone (show iR ≤ i by simp [Fin.le_def, iR]; omega); dsimp [μ]; linarith
  have hne_μ : ∀ i, lam i ≠ μ := fun i ↦
    if hi : i.val < p then ne_of_lt (hlt_μ i hi) else ne_of_gt (hgt_μ i (Nat.le_of_not_lt hi))
  have hl₁_eq : l₁ = (List.ofFn c).take p := by rw [hsplit, List.take_left]
  have hl₂_eq : l₂ = (List.ofFn c).drop p := by rw [hsplit, List.drop_left]
  let c' : Fin m → ℝ := fun i ↦ c i * (lam i - μ)
  let w₁ := (List.ofFn c').take p
  let w₂ := (List.ofFn c').drop p
  have hf₁ : List.Forall₂ (fun x y ↦ ∃ s, 0 < (-1 : ℝ) * s ∧ y = x * s) l₁ w₁ := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [w₁, p, List.length_take, List.length_ofFn, hp_lt.le], fun j hj₁ _ ↦ ?_⟩
    exact ⟨lam ⟨j, lt_trans hj₁ hp_lt⟩ - μ, by linarith [hlt_μ ⟨j, lt_trans hj₁ hp_lt⟩ hj₁],
      by simp [hl₁_eq, w₁, c']⟩
  have hf₂ : List.Forall₂ (fun x y ↦ ∃ s, 0 < (1 : ℝ) * s ∧ y = x * s) l₂ w₂ := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp only [w₂, List.length_drop, List.length_ofFn, p]; omega, fun j hj₁ _ ↦ ?_⟩
    have hjm : p + j < m := by omega
    exact ⟨lam ⟨p + j, hjm⟩ - μ, by linarith [hgt_μ ⟨p + j, hjm⟩ (Nat.le_add_right p j)],
      by simp [hl₂_eq, w₂, c']⟩
  have hfn₁ := filterNonzero_forall₂_mul hf₁
  have hfn₂ := filterNonzero_forall₂_mul hf₂
  obtain ⟨a', ha'_last, s₁, hs₁, ha'_eq⟩ := forall₂_getLast? hfn₁ hlast
  obtain ⟨b', hb'_head, s₂, hs₂, hb'_eq⟩ := forall₂_head? hfn₂ hhead
  have ha'b' : ¬ a' * b' < 0 := by
    rw [ha'_eq, hb'_eq, show a * s₁ * (b * s₂) = (a * b) * (s₁ * s₂) by ring]
    exact not_lt_of_ge (mul_pos_of_neg_of_neg hab (by nlinarith)).le
  have hsc_orig : listSignChanges (List.ofFn c) =
      signChangesNonzero (filterNonzero l₁) + 1 + signChangesNonzero (filterNonzero l₂) := by
    classical
    rw [listSignChanges, hsplit, filterNonzero_append,
      signChangesNonzero_append_of_last_head hlast hhead]; simp [hab]
  have hsc_new : listSignChanges (List.ofFn c') =
      signChangesNonzero (filterNonzero w₁) + signChangesNonzero (filterNonzero w₂) := by
    classical
    rw [listSignChanges, ← List.take_append_drop p (List.ofFn c'), filterNonzero_append,
      signChangesNonzero_append_of_last_head ha'_last hb'_head]; simp [ha'b']
  have hsc_lt : listSignChanges (List.ofFn c') < listSignChanges (List.ofFn c) := by
    rw [hsc_new, hsc_orig, signChangesNonzero_eq_of_forall₂_mul hfn₁,
      signChangesNonzero_eq_of_forall₂_mul hfn₂]; omega
  have ha_mem := mem_filterNonzero_iff.mp (List.mem_of_getLast? hlast)
  obtain ⟨i₀, hi₀⟩ := List.mem_ofFn.mp (hsplit ▸ List.mem_append_left l₂ ha_mem.1)
  exact ⟨μ, hne_μ, ⟨i₀, mul_ne_zero (hi₀ ▸ ha_mem.2) (sub_ne_zero.mpr (hne_μ i₀))⟩, hsc_lt⟩

end SignChanges

/-! ### Laguerre's rule of signs and Pólya–Szegő zero bounds -/

section LaguerreAndPolyaSzego

private theorem expPoly_ne_zero_of_signChanges_eq_zero {m : ℕ} {c lam : Fin m → ℝ}
    (hc : ∃ i, c i ≠ 0) (h0 : listSignChanges (List.ofFn c) = 0) (t : ℝ) :
    expPoly c lam t ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hc
  have hmem : ∀ i : Fin m, c i ∈ List.ofFn c := fun i ↦ List.mem_ofFn.mpr ⟨i, rfl⟩
  rcases all_nonneg_or_all_nonpos_of_signChanges_eq_zero h0 with hnonneg | hnonpos
  · have hpos_i₀ : 0 < c i₀ := lt_of_le_of_ne (hnonneg _ (hmem i₀)) hi₀.symm
    have hle : c i₀ * exp (lam i₀ * t) ≤ expPoly c lam t := by
      rw [expPoly_def]
      exact Finset.single_le_sum (f := fun i ↦ c i * exp (lam i * t))
        (fun i _ ↦ mul_nonneg (hnonneg _ (hmem i)) (exp_pos _).le) (Finset.mem_univ i₀)
    exact (lt_of_lt_of_le (mul_pos hpos_i₀ (exp_pos _)) hle).ne'
  · have hneg_i₀ : c i₀ < 0 := lt_of_le_of_ne (hnonpos _ (hmem i₀)) hi₀
    have hle : expPoly c lam t ≤ c i₀ * exp (lam i₀ * t) := by
      rw [expPoly_def]
      have hneg_sum : -(c i₀ * exp (lam i₀ * t)) ≤
          ∑ i : Fin m, -(c i * exp (lam i * t)) :=
        Finset.single_le_sum (f := fun i ↦ -(c i * exp (lam i * t)))
          (fun i _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
            (hnonpos _ (hmem i)) (exp_pos _).le)) (Finset.mem_univ i₀)
      rw [Finset.sum_neg_distrib] at hneg_sum; linarith
    exact (lt_of_le_of_lt hle (mul_neg_of_neg_of_pos hneg_i₀ (exp_pos _))).ne

/-- **Laguerre's rule of signs** for exponential polynomials: if $\lambda_0 < \dots < \lambda_{m-1}$
are strictly increasing and $c \ne 0$, then the sum of zero multiplicities of
$f(t) = \sum_i c_i e^{\lambda_i t}$ over any finite set of real numbers is at most the number of
sign changes in $(c_0, \dots, c_{m-1})$. -/
theorem sum_zeroMultiplicity_expPoly_le_signChanges {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hc : ∃ i, c i ≠ 0) {S : Finset ℝ} {mult : ℝ → ℕ}
    (hmult : ∀ x ∈ S, 1 ≤ mult x ∧ HasZeroMultiplicityAt (expPoly c lam) x (mult x)) :
    ∑ x ∈ S, mult x ≤ listSignChanges (List.ofFn c) := by
  have hmain : ∀ k : ℕ, ∀ (c lam : Fin m → ℝ),
      StrictMono lam → (∃ i, c i ≠ 0) → listSignChanges (List.ofFn c) ≤ k →
      ∀ (S : Finset ℝ) (mult : ℝ → ℕ),
        (∀ x ∈ S, 1 ≤ mult x ∧ HasZeroMultiplicityAt (expPoly c lam) x (mult x)) →
        ∑ x ∈ S, mult x ≤ listSignChanges (List.ofFn c) := by
    intro k
    induction k with
    | zero =>
      intro c lam _ hc hsc S mult hmult
      have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        expPoly_ne_zero_of_signChanges_eq_zero hc (Nat.eq_zero_of_le_zero hsc) x
          ((hmult x hx).2.apply_eq_zero (hmult x hx).1)
      simp [hSempty]
    | succ k ih =>
      intro c lam hlam hc hsc S mult hmult
      by_cases hsc0 : listSignChanges (List.ofFn c) = 0
      · exact ih c lam hlam hc (by omega) S mult hmult
      · by_cases hS : S.Nonempty
        · obtain ⟨μ, _, hc', hlt⟩ :=
            exists_shift_signChanges_lt hlam (Nat.pos_of_ne_zero hsc0)
          have hlam' : StrictMono (fun i ↦ lam i - μ) := fun _ _ hij ↦ sub_lt_sub_right (hlam hij) μ
          have hg_eq : expPoly c (fun i ↦ lam i - μ) =
              fun t ↦ exp (-μ * t) * expPoly c lam t := by
            ext t; rw [exp_mul_expPoly]; simp only [expPoly_def]
            exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
          have hmult_g : ∀ x ∈ S, 1 ≤ mult x ∧
              HasZeroMultiplicityAt (expPoly c (fun i ↦ lam i - μ)) x (mult x) :=
            fun x hx ↦ ⟨(hmult x hx).1, by
              rw [hg_eq]
              exact (hasZeroMultiplicityAt_exp_mul_iff (contDiff_expPoly c lam) (-μ) x
                (mult x)).mpr (hmult x hx).2⟩
          obtain ⟨S', mult', hmult', hrolle⟩ :=
            exists_finset_zeroMultiplicity_deriv_of_contDiff
              (contDiff_expPoly c (fun i ↦ lam i - μ)) hS hmult_g
          rw [deriv_expPoly] at hmult'
          have hih := ih (fun i ↦ c i * (lam i - μ)) (fun i ↦ lam i - μ) hlam' hc'
            (by omega) S' mult' hmult'
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  exact hmain (listSignChanges (List.ofFn c)) c lam hlam hc le_rfl S mult hmult

/-- A nonzero exponential polynomial with strictly increasing exponents has at most
`listSignChanges (List.ofFn c)` distinct real zeros. -/
theorem card_zeros_expPoly_le_signChanges {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hc : ∃ i, c i ≠ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ S, expPoly c lam x = 0) :
    S.card ≤ listSignChanges (List.ofFn c) := by
  simpa using sum_zeroMultiplicity_expPoly_le_signChanges hlam hc (S := S) (mult := fun _ ↦ 1)
    fun x hx ↦ ⟨le_rfl, (hasZeroMultiplicityAt_one_iff _ x).mpr (hS x hx)⟩

/-- **Pólya–Szegő zero bound** for `Fin`-indexed exponential polynomials: a nonzero exponential
polynomial with $m$ strictly increasing exponents has total zero multiplicity at most $m - 1$. -/
theorem sum_zeroMultiplicity_expPoly_le_card_sub_one {m : ℕ} {c lam : Fin m → ℝ}
    (hlam : StrictMono lam) (hc : ∃ i, c i ≠ 0) {S : Finset ℝ} {mult : ℝ → ℕ}
    (hmult : ∀ x ∈ S, 1 ≤ mult x ∧ HasZeroMultiplicityAt (expPoly c lam) x (mult x)) :
    ∑ x ∈ S, mult x ≤ m - 1 := by
  calc
    ∑ x ∈ S, mult x ≤ listSignChanges (List.ofFn c) :=
      sum_zeroMultiplicity_expPoly_le_signChanges hlam hc hmult
    _ ≤ (List.ofFn c).length - 1 := signChanges_le_length_sub_one _
    _ = m - 1 := by simp

end LaguerreAndPolyaSzego
end PaperLib.Real
