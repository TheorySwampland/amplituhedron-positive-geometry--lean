import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Relative open patches of different dimensions

Restrict a hypothetical injection to a small sphere in its open domain.
Subtract the values at opposite points and normalize. Borsuk–Ulam rules
out the resulting continuous odd map to a sphere of lower dimension.

This argument only needs topology, so it applies before any discussion
of smooth charts or orientations in Appendix A.1.
-/

noncomputable section

namespace Boundary

private theorem sphere_no_injection {m : ℕ}
    (g : AntipodalSphere (m + 1) → EuclideanSpace ℝ (Fin m))
    (hg : Continuous g) : ¬ Function.Injective g := by
  intro hginj
  let σ := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ : σ * σ = 1 := by decide
  let w := fun x ↦ g x - g (σ • x)
  have hw : Continuous w :=
    hg.sub (hg.comp (AntipodalSphere.continuous_const_smul_antipodalSphere σ))
  have hw0 (x : AntipodalSphere (m + 1)) : w x ≠ 0 := by
    intro he
    have hx : x = σ • x := hginj (sub_eq_zero.mp he)
    have hx0 : x.1 = 0 := by
      apply PiLp.ext
      intro i
      have hi := congrArg (fun y : AntipodalSphere (m + 1) ↦ y.1 i) hx
      simp only [σ, AntipodalSphere.val_smul_apply, zmod2Sign_gen, neg_one_mul] at hi
      rw [PiLp.zero_apply]
      linarith
    exact one_ne_zero ((AntipodalSphere.norm_val x).symm.trans (norm_eq_zero.mpr hx0))
  let u : AntipodalSphere (m + 1) → AntipodalSphere m := fun x ↦
    ⟨‖w x‖⁻¹ • w x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw0 x))]⟩
  apply no_antipodal_map_sphere_succ m u
  · exact Continuous.subtype_mk ((hw.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hw0 x))).smul hw) _
  · intro a x
    rcases eq_or_ne a 1 with rfl | ha
    · simp only [one_smul]
    · have ha' : a = σ := eq_ofAdd_one_of_ne_one ha
      subst a
      have hneg : w (σ • x) = -w x := by
        dsimp only [w]
        rw [← mul_smul, hσ, one_smul, neg_sub]
      apply Subtype.ext
      rw [AntipodalSphere.val_smul]
      change ‖w (σ • x)‖⁻¹ • w (σ • x) = zmod2Sign σ • (‖w x‖⁻¹ • w x)
      rw [hneg, norm_neg, smul_neg, show zmod2Sign σ = -1 from zmod2Sign_gen, neg_one_smul]

/-- A continuous map from a nonempty open real coordinate patch into fewer
coordinates must identify two distinct points of the patch. -/
theorem no_injection_of_lt {m n : ℕ} (hmn : m < n)
    (V : Set (Fin n → ℝ)) (h : IsOpen V) (h' : V.Nonempty)
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (hc : ContinuousOn f V) : ¬ Set.InjOn f V := by
  intro hi
  obtain ⟨x, hx⟩ := h'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h x hx
  let pad : AntipodalSphere (m + 1) → Fin n → ℝ :=
    fun y i ↦ if h : i.val < m + 1 then y.1 ⟨i.val, h⟩ else 0
  have pc : Continuous pad := by
    apply continuous_pi
    intro i
    dsimp only [pad]
    split_ifs with h
    · exact (EuclideanSpace.proj ⟨i.val, h⟩).continuous.comp AntipodalSphere.continuous_val
    · exact continuous_const
  have pi : Function.Injective pad := by
    intro u v huv
    apply AntipodalSphere.ext
    intro j
    simpa only [pad, Fin.val_castLE, dite_eq_left j.isLt] using congrFun huv (j.castLE hmn)
  have pb (y : AntipodalSphere (m + 1)) : ‖pad y‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    dsimp only [pad]
    split_ifs with h
    · rw [Real.norm_eq_abs]
      exact AntipodalSphere.abs_apply_le_one y _
    · simp
  let point := fun y ↦ x + (r / 2) • pad y
  have point_c : Continuous point := (continuous_const (y := x)).add ((continuous_const (y := r / 2)).smul pc)
  have point_v (y) : point y ∈ V := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [point]
    rw [add_sub_cancel_left, norm_smul_of_nonneg (half_pos hr).le]
    exact (mul_le_of_le_one_right (half_pos hr).le (pb y)).trans_lt (half_lt_self hr)
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  apply sphere_no_injection (e ∘ f ∘ point) (e.continuous.comp (hc.comp_continuous point_c point_v))
  intro y z hyz
  have he : point y = point z := hi (point_v y) (point_v z) (e.injective hyz)
  exact pi (smul_right_injective _ (half_pos hr).ne' (add_left_cancel he))

/-- The dimensions at issue for the fourth recursive component. -/
theorem no_injection_12_8 (V : Set (Fin 12 → ℝ)) (h : IsOpen V) (h' : V.Nonempty)
    (f : (Fin 12 → ℝ) → (Fin 8 → ℝ)) (hc : ContinuousOn f V) : ¬ Set.InjOn f V :=
  no_injection_of_lt (by decide) V h h' f hc

end Boundary
