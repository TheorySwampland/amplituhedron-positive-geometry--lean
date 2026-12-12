import Boundary.Affine
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Detecting an actual codimension-one component

In an affine chart a finite sign description yields one complex polynomial
vanishing on the whole relative boundary but outside the prime of its parent.
A prime over this boundary ideal with sufficiently large coheight must then
be a minimal prime. This argument uses neither smoothness nor normality.
-/

noncomputable section

namespace Boundary.Affine

open Filter MvPolynomial Topology

variable {ι : Type} {P Q : Variety ι} {S : Set (Point ι)} {n : ℕ}

private theorem eval_complexify_zero (p : MvPolynomial ι ℝ) (x : Point ι) :
    eval (cx x) (MvPolynomial.map Complex.ofRealHom p) = 0 ↔ eval x p = 0 := by
  have he : eval (cx x) (MvPolynomial.map Complex.ofRealHom p) = (eval x p : ℂ) :=
    (MvPolynomial.map_eval Complex.ofRealHom x p).symm
  rw [he, Complex.ofReal_eq_zero]

/-- A sign condition is locally constant on the real locus whenever it is
defined by a polynomial in the parent's ideal or is strict at the point. -/
private theorem sign_local {x : Point ι} (hx : x ∈ realLocus P) (p : MvPolynomial ι ℝ)
    (hp : MvPolynomial.map Complex.ofRealHom p ∉ P.asIdeal → eval x p ≠ 0) :
    ∀ᶠ y in 𝓝[realLocus P] x,
      (0 < eval x p ↔ 0 < eval y p) ∧ (eval x p < 0 ↔ eval y p < 0) := by
  by_cases h : MvPolynomial.map Complex.ofRealHom p ∈ P.asIdeal
  · have hz {z : Point ι} (hz : z ∈ realLocus P) : eval z p = 0 :=
      (eval_complexify_zero p z).mp (mem_realLocus.mp hz _ h)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hz hx, hz hy]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hc : ContinuousWithinAt (fun y : Point ι => eval y p) (realLocus P) x :=
      (continuous_eval p).continuousWithinAt
    rcases lt_or_gt_of_ne (hp h) with hlt | hgt
    · have he : ∀ᶠ y in 𝓝[realLocus P] x, eval y p < 0 := hc.tendsto.eventually (gt_mem_nhds hlt)
      filter_upwards [he] with y hy
      exact ⟨iff_of_false (not_lt_of_ge hlt.le) (not_lt_of_ge hy.le), iff_of_true hlt hy⟩
    · have he : ∀ᶠ y in 𝓝[realLocus P] x, 0 < eval y p := hc.tendsto.eventually (lt_mem_nhds hgt)
      filter_upwards [he] with y hy
      exact ⟨iff_of_true hgt hy, iff_of_false (not_lt_of_ge hgt.le) (not_lt_of_ge hy.le)⟩

/-- Discard polynomial conditions which vanish identically on the complex
parent. Their remaining product vanishes on the relative boundary. -/
theorem FiniteSigns.boundary_strict (hs : FiniteSigns S) (hsub : S ⊆ realLocus P) :
    P.asIdeal < equations (boundary P S) := by
  classical
  obtain ⟨L, hL⟩ := hs
  let f : MvPolynomial ι ℝ → Poly ι := MvPolynomial.map Complex.ofRealHom
  let T := L.filter fun p => f p ∉ P.asIdeal
  have hn : ∏ p ∈ T, f p ∉ P.asIdeal := by
    intro hm
    obtain ⟨p, hT, hp⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    exact (Finset.mem_filter.mp hT).2 hp
  have he : ∏ p ∈ T, f p ∈ equations (boundary P S) := by
    refine mem_equations.mpr fun x hx => ?_
    rw [map_prod]
    by_contra hne
    have hi := hsub hx.1
    apply hx.2
    refine ⟨hi, ?_⟩
    have hc : ∀ᶠ y in 𝓝[realLocus P] x, ∀ p ∈ L,
        (0 < eval x p ↔ 0 < eval y p) ∧ (eval x p < 0 ↔ eval y p < 0) := by
      refine (eventually_all_finset L).mpr fun p hp => sign_local hi p fun h hzero => ?_
      have ht : p ∈ T := Finset.mem_filter.mpr ⟨hp, h⟩
      exact hne (Finset.prod_eq_zero ht ((eval_complexify_zero p x).mpr hzero))
    exact hc.mono fun y hy => (hL x y hy).mp hx.1
  have hsub' : boundary P S ⊆ realLocus P := fun _ hx => hsub hx.1
  exact lt_of_le_not_ge (subset_realLocus_iff.mp hsub') (fun h => hn (h he))

theorem RegularRegion.boundary_strict (h : RegularRegion P S n) :
    P.asIdeal < equations (boundary P S) :=
  h.signs.boundary_strict h.subset

/-- A prime over the actual boundary with coheight at least the predicted
dimension is a codimension-one irreducible component of its complex closure. -/
theorem RegularRegion.component (h : RegularRegion P S (n + 1))
    (he : equations (boundary P S) ≤ Q.asIdeal) (hd : (n : ℕ∞) ≤ dim Q) :
    Component P S Q := by
  have hPQ : P < Q := h.boundary_strict.trans_le he
  have hd' : ((n + 1 : ℕ) : ℕ∞) ≤ dim Q + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left hd 1
  have heq : dim Q + 1 = dim P :=
    le_antisymm (Order.coheight_add_one_le hPQ) (h.dimension.le.trans hd')
  refine ⟨⟨⟨Q.isPrime, he⟩, ?_⟩, heq⟩
  intro I hI hIQ
  by_contra hQI
  let R : Variety ι := ⟨I, hI.1⟩
  have hPR : P < R := h.boundary_strict.trans_le hI.2
  have hRQ : R < Q := lt_of_le_not_ge hIQ hQI
  have hr : dim R < ((n + 1 : ℕ) : ℕ∞) :=
    Order.coheight_le_coe_iff.mp h.dimension.le R hPR
  exact hr.not_ge (hd'.trans (Order.coheight_add_one_le hRQ))

/-!
## Equivalence with the affine sign convention in ABL §2.1
-/

/-- A finite union of simultaneous polynomial equations and strict positive
inequalities. This is the description after choosing an affine section. -/
def BasicUnion (S : Set (Point ι)) : Prop :=
  ∃ L : Finset (Finset (MvPolynomial ι ℝ) × Finset (MvPolynomial ι ℝ)),
    ∀ x, x ∈ S ↔ ∃ a ∈ L, (∀ p ∈ a.1, eval x p = 0) ∧ (∀ p ∈ a.2, 0 < eval x p)

private theorem zero_of_same_sign {a b : ℝ}
    (hs : (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)) (ha : a = 0) : b = 0 := by
  subst a
  exact le_antisymm (not_lt.mp fun hb => lt_irrefl _ (hs.1.mpr hb))
    (not_lt.mp fun hb => lt_irrefl _ (hs.2.mpr hb))

theorem BasicUnion.finiteSigns (h : BasicUnion S) : FiniteSigns S := by
  classical
  obtain ⟨L, hL⟩ := h
  let F := L.biUnion fun a => a.1 ∪ a.2
  have mono {x y : Point ι}
      (hxy : ∀ p ∈ F, (0 < eval x p ↔ 0 < eval y p) ∧ (eval x p < 0 ↔ eval y p < 0))
      (hx : x ∈ S) : y ∈ S := by
    obtain ⟨a, ha, he, hp⟩ := (hL x).mp hx
    refine (hL y).mpr ⟨a, ha, fun p h => ?_, fun p h => ?_⟩
    · have hF : p ∈ F := Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_left _ h⟩
      exact zero_of_same_sign (hxy p hF) (he p h)
    · have hF : p ∈ F := Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_right _ h⟩
      exact (hxy p hF).1.mp (hp p h)
  refine ⟨F, fun x y hxy => ⟨mono hxy, mono ?_⟩⟩
  exact fun p h => ⟨(hxy p h).1.symm, (hxy p h).2.symm⟩

/-- There are finitely many possible lists of zero and strictly positive
constraints. Keep precisely the lists realized by a point of the region. -/
theorem FiniteSigns.basicUnion (h : FiniteSigns S) : BasicUnion S := by
  classical
  obtain ⟨L, hL⟩ := h
  let A (x : Point ι) := L.filter fun p => eval x p = 0
  let M := L ∪ L.image Neg.neg
  let B (x : Point ι) := M.filter fun p => 0 < eval x p
  let D (x : Point ι) := (A x, B x)
  have hf : (D '' S).Finite := by
    apply (L.powerset ×ˢ M.powerset).finite_toSet.subset
    rintro _ ⟨x, _, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
       Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  refine ⟨hf.toFinset, fun y => ?_⟩
  simp only [Set.Finite.mem_toFinset]
  constructor
  · intro hy
    exact ⟨D y, ⟨y, hy, rfl⟩, fun p hp => (Finset.mem_filter.mp hp).2,
      fun p hp => (Finset.mem_filter.mp hp).2⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, he, hpos⟩
  refine (hL x y ?_).mp hx
  intro p hp
  rcases lt_trichotomy 0 (eval x p) with hlt | hzero | hgt
  · have hy : 0 < eval y p :=
      hpos p (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, hlt⟩)
    simp [hlt, hy, not_lt_of_ge hlt.le, not_lt_of_ge hy.le]
  · have hy : eval y p = 0 := he p (Finset.mem_filter.mpr ⟨hp, hzero.symm⟩)
    simp [← hzero, hy]
  · have hn : -p ∈ M := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hy : 0 < eval y (-p) := hpos (-p) (Finset.mem_filter.mpr ⟨hn, by simpa using hgt⟩)
    rw [map_neg, neg_pos] at hy
    simp [hgt, hy, not_lt_of_ge hgt.le, not_lt_of_ge hy.le]

theorem finiteSigns_iff_basicUnion : FiniteSigns S ↔ BasicUnion S :=
  ⟨FiniteSigns.basicUnion, BasicUnion.finiteSigns⟩

end Boundary.Affine
