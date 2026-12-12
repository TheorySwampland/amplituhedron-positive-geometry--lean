import Boundary.PluckerTrace

/-!
# Maximal projective components meeting the chosen chart

Use homogeneous tests on alternating Plücker coordinates. An irreducible
component with nonempty pivot chart is uniquely determined by its affine
trace. Affine minimal primes therefore select actual maximal projective
components of the closure, even when other components miss the chart.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix MvPolynomial Set

abbrev HPoly := MvPolynomial Label ℂ

def Vanishes (S : Set CFrame) (F : HPoly) : Prop :=
  ∀ Y ∈ S, eval (delta Y) F = 0

/-- The criterion for projective irreducibility by pairs of homogeneous
equations, including the existence of a nonzero representative. -/
structure IntegralSet (S : Set CFrame) : Prop where
  nonempty : ∃ Y ∈ S, ∃ I : Label, delta Y I ≠ 0
  prime : ∀ {m n : ℕ} {F G : HPoly}, F.IsHomogeneous m → G.IsHomogeneous n →
    Vanishes S (F * G) → Vanishes S F ∨ Vanishes S G

/-- A maximal irreducible closed component in the homogeneous-equation
topology on frames. -/
structure MaximalComponent (W V : Set CFrame) : Prop where
  closed : projClosure W = W
  irreducible : IntegralSet W
  subset : W ⊆ V
  maximal : ∀ T, projClosure T = T → IntegralSet T → W ⊆ T → T ⊆ V → T ⊆ W

theorem subset_projClosure (S : Set CFrame) : S ⊆ projClosure S :=
  fun Y hy _ _ _ h => h Y hy

theorem projClosure_min {S T : Set CFrame} (h : S ⊆ T) : projClosure S ⊆ projClosure T :=
  fun _ hy d F hf hv => hy d F hf (fun Z hZ => hv Z (h hZ))

theorem projClosure_idem (S : Set CFrame) : projClosure (projClosure S) = projClosure S := by
  apply Set.Subset.antisymm _ (subset_projClosure _)
  exact fun _ hy d F hf hv => hy d F hf (fun _ hZ => hZ d F hf hv)

theorem Vanishes.mono {S T : Set CFrame} {F : HPoly} (hv : Vanishes T F) (h : S ⊆ T) :
    Vanishes S F := fun Y hY => hv Y (h hY)

theorem Vanishes.closure {S : Set CFrame} {F : HPoly} {d : ℕ} (hv : Vanishes S F)
    (hf : F.IsHomogeneous d) : Vanishes (projClosure S) F :=
  fun _ hY => hY d F hf hv

theorem IntegralSet.closure {S : Set CFrame} (h : IntegralSet S) :
    IntegralSet (projClosure S) := by
  obtain ⟨Y, hY, hI⟩ := h.nonempty
  refine ⟨⟨Y, subset_projClosure S hY, hI⟩, ?_⟩
  intro m n F G hf hg hv
  exact (h.prime hf hg (hv.mono (subset_projClosure S))).imp
    (fun hF => hF.closure hf) (fun hG => hG.closure hg)

/-- The equation criterion rules out a decomposition into two proper closed subsets. -/
theorem IntegralSet.cover {S A B : Set CFrame} (h : IntegralSet S)
    (ha : projClosure A = A) (hb : projClosure B = B) (hab : S ⊆ A ∪ B) :
    S ⊆ A ∨ S ⊆ B := by
  by_contra hn
  obtain ⟨X, hx, hxa⟩ := Set.not_subset.mp (show ¬ S ⊆ A from fun h => hn (.inl h))
  obtain ⟨Y, hy, hyb⟩ := Set.not_subset.mp (show ¬ S ⊆ B from fun h => hn (.inr h))
  rw [← ha] at hxa
  rw [← hb] at hyb
  change ¬ ∀ m : ℕ, ∀ F : HPoly, F.IsHomogeneous m → Vanishes A F →
    eval (delta X) F = 0 at hxa
  change ¬ ∀ n : ℕ, ∀ G : HPoly, G.IsHomogeneous n → Vanishes B G →
    eval (delta Y) G = 0 at hyb
  push Not at hxa hyb
  obtain ⟨m, F, hf, hfa, hnF⟩ := hxa
  obtain ⟨n, G, hg, hgb, hnG⟩ := hyb
  have hv : Vanishes S (F * G) := by
    intro Z hZ
    rw [map_mul]
    exact mul_eq_zero.mpr ((hab hZ).imp (hfa Z) (hgb Z))
  exact (h.prime hf hg hv).elim (fun hF => hnF (hF X hx)) (fun hG => hnG (hG Y hy))

theorem vanishes_on_graph {S : Set CPoint} {F : HPoly} :
    Vanishes (graph '' S) F ↔ bind₁ graphPoly F ∈ vanishingIdeal ℂ S := by
  constructor
  · intro h x hx
    exact (eval_graph_pullback F x).trans (h _ ⟨x, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    exact (eval_graph_pullback F x).symm.trans (h x hx)

theorem vanishes_on_extension {S : Set CPoint} {p : MvPolynomial Idx ℂ} {F : HPoly}
    (he : ∀ x : CPoint, eval (delta (graph x)) F = eval x p) :
    Vanishes (graph '' S) F ↔ p ∈ vanishingIdeal ℂ S := by
  constructor
  · intro h x hx
    exact (he x).symm.trans (h _ ⟨x, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    exact (he x).trans (h x hx)

theorem graph_prime_irreducible (P : Affine.Variety Idx) :
    IntegralSet (graph '' zeroLocus ℂ P.asIdeal) := by
  have hI : vanishingIdeal ℂ (zeroLocus ℂ P.asIdeal) = P.asIdeal := by simp
  have hne : (zeroLocus ℂ P.asIdeal).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, MvPolynomial.vanishingIdeal_empty] at hI
    exact P.isPrime.ne_top hI.symm
  obtain ⟨x, hx⟩ := hne
  refine ⟨⟨_, ⟨x, hx, rfl⟩, pcols, by rw [delta_piv]; exact one_ne_zero⟩, ?_⟩
  intro m n F G _ _ hv
  rw [vanishes_on_graph, map_mul, hI] at hv
  rw [vanishes_on_graph, vanishes_on_graph, hI]
  exact P.isPrime.mem_or_mem hv

/-- Closing the graph of the affine variety inside the full homogeneous space. -/
def compactify (P : Affine.Variety Idx) : Set CFrame :=
  projClosure (graph '' zeroLocus ℂ P.asIdeal)

theorem compactify_chart (P : Affine.Variety Idx) :
    graph ⁻¹' compactify P = zeroLocus ℂ P.asIdeal := by
  apply Set.Subset.antisymm
  · intro x hx p hp
    obtain ⟨d, F, hf, he⟩ := homogeneous_extension p
    have hv : Vanishes (graph '' zeroLocus ℂ P.asIdeal) F :=
      (vanishes_on_extension he).mpr (fun _ hy => hy p hp)
    exact (he x).symm.trans (hv.closure hf _ hx)
  · intro x hx
    exact subset_projClosure _ ⟨x, hx, rfl⟩

theorem compactify_meets (P : Affine.Variety Idx) :
    (graph ⁻¹' compactify P).Nonempty := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _⟩ := (graph_prime_irreducible P).nonempty
  exact ⟨x, subset_projClosure _ ⟨x, hx, rfl⟩⟩

theorem graph_mem_of_mul {T : Set CFrame} (hc : projClosure T = T)
    {U : Mat 4 4 ℂ} {x : CPoint} (hu : U.det ≠ 0) (h : U * graph x ∈ T) : graph x ∈ T := by
  rw [← hc]
  intro d F hf hv
  have he := hv _ h
  rw [delta_mul_left, hf.eval_smul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero d hu)

/-- The pivot minor times an equation vanishing on a chart vanishes
globally. Irreducibility removes the extra factor when the chart meets T. -/
theorem IntegralSet.vanishes_of_chart {T : Set CFrame} (hi : IntegralSet T)
    (hc : projClosure T = T) (hne : (graph ⁻¹' T).Nonempty)
    {d : ℕ} {F : HPoly} (hf : F.IsHomogeneous d)
    (hv : Vanishes (graph '' (graph ⁻¹' T)) F) : Vanishes T F := by
  have hprod : Vanishes T (X pcols * F) := by
    intro Y hY
    rw [map_mul, eval_X]
    by_cases hp : delta Y pcols = 0
    · rw [hp, zero_mul]
    obtain ⟨x, hx⟩ := exists_graph Y hp
    have hxT : graph x ∈ T := graph_mem_of_mul hc (U := Y.submatrix id pcols) hp
      (by rw [← hx]; exact hY)
    have hv' := hv _ ⟨x, hxT, rfl⟩
    rw [hx, delta_mul_left, hf.eval_smul, hv', mul_zero, mul_zero]
  obtain ⟨x, hx⟩ := hne
  refine (hi.prime (isHomogeneous_X ℂ pcols) hf hprod).resolve_left ?_
  intro h
  have he := h _ hx
  rw [eval_X, delta_piv] at he
  exact one_ne_zero he

theorem IntegralSet.prime_chart {T : Set CFrame} (hi : IntegralSet T)
    (hc : projClosure T = T) (hne : (graph ⁻¹' T).Nonempty) :
    (vanishingIdeal ℂ (graph ⁻¹' T)).IsPrime := by
  rw [Ideal.isPrime_iff]
  have hsub : graph '' (graph ⁻¹' T) ⊆ T := Set.image_preimage_subset _ _
  constructor
  · intro he
    obtain ⟨x, hx⟩ := hne
    have h1 : (1 : Affine.Poly Idx) ∈ vanishingIdeal ℂ (graph ⁻¹' T) := by
      rw [he]
      exact Submodule.mem_top
    exact one_ne_zero ((map_one (aeval x : Affine.Poly Idx →ₐ[ℂ] ℂ)).symm.trans (h1 x hx))
  · intro p q hpq
    obtain ⟨d, F, hf, ef⟩ := homogeneous_extension p
    obtain ⟨e, G, hg, eg⟩ := homogeneous_extension q
    have hprod : Vanishes (graph '' (graph ⁻¹' T)) (F * G) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [map_mul, ef, eg, ← map_mul]
      exact hpq x hx
    have hv := hi.vanishes_of_chart hc hne (hf.mul hg) hprod
    exact (hi.prime hf hg hv).imp
      (fun h => (vanishes_on_extension ef).mp (h.mono hsub))
      (fun h => (vanishes_on_extension eg).mp (h.mono hsub))

/-- A locally minimal prime yields an actual maximal irreducible projective
component. The full closure on the right may have components disjoint from
the pivot chart. -/
theorem component_of_minimal_prime {S : Set CFrame} (P : Affine.Variety Idx)
    (hP : (vanishingIdeal ℂ (graphTrace S)).IsMinimalPrime P.asIdeal) :
    MaximalComponent (compactify P) (projClosure S) := by
  have hchart : zeroLocus ℂ P.asIdeal ⊆ graph ⁻¹' projClosure S := by
    rw [graph_preimage_projClosure]
    exact zeroLocus_anti_mono hP.le
  refine ⟨projClosure_idem _, (graph_prime_irreducible P).closure, ?_, ?_⟩
  · have h : graph '' zeroLocus ℂ P.asIdeal ⊆ projClosure S := by
      rintro _ ⟨x, hx, rfl⟩
      exact hchart hx
    exact (projClosure_min h).trans (projClosure_idem S).le
  · intro T hT hi hwt htv
    have hwt' : zeroLocus ℂ P.asIdeal ⊆ graph ⁻¹' T := by
      rw [← compactify_chart P]
      exact Set.preimage_mono hwt
    have hn : (graph ⁻¹' T).Nonempty :=
      (compactify_meets P).mono (Set.preimage_mono hwt)
    have hmin : vanishingIdeal ℂ (graphTrace S) ≤ vanishingIdeal ℂ (graph ⁻¹' T) := by
      have hh : graph ⁻¹' T ⊆ graph ⁻¹' projClosure S := Set.preimage_mono htv
      rw [graph_preimage_projClosure] at hh
      exact le_zeroLocus_iff_le_vanishingIdeal.mp hh
    have hle : vanishingIdeal ℂ (graph ⁻¹' T) ≤ P.asIdeal := by
      simpa using vanishingIdeal_anti_mono (k := ℂ) hwt'
    have hge := hP.2 ⟨hi.prime_chart hT hn, hmin⟩ hle
    have ht : graph ⁻¹' T ⊆ zeroLocus ℂ P.asIdeal :=
      le_zeroLocus_iff_le_vanishingIdeal.mpr hge
    intro Y hY d F hf hv
    exact hi.vanishes_of_chart hT hn hf
      (fun Z hZ => hv Z (Set.image_mono ht hZ)) Y hY

theorem projective_component_of_real_minimal_prime {S : Set Frame} (P : Affine.Variety Idx)
    (hP : (Affine.equations (traceReal S)).IsMinimalPrime P.asIdeal) :
    MaximalComponent (compactify P) (projClosure (toComplex '' S)) := by
  apply component_of_minimal_prime
  rw [graphTrace_complex]
  exact hP

theorem compactify_chart_ideal (P : Affine.Variety Idx) :
    vanishingIdeal ℂ (graph ⁻¹' compactify P) = P.asIdeal := by
  rw [compactify_chart]
  simp

end Boundary.Pivot.Plucker
