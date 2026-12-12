import Projection.Normal.Chart
import Boundary.RealLocalRing

/-!
# A negative-square certificate on a dense real set

The pencil argument may be checked on real representatives. Its conclusion
concerns the full complex affine coordinate ring of a standard chart.
-/

noncomputable section

namespace Boundary.Normal

open Set Projective Projectivization MvPolynomial Boundary.Affine Canonical
open scoped Ideal.Quotient

variable {ι : Type} {p : Point ι} {S : Set (Point ι)}
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

def Square (S : Set (Point ι)) (p : Point ι) : Prop :=
  p ∈ S ∧ ∃ A d D : MvPolynomial ι ℝ, (∃ x ∈ S, eval x d ≠ 0) ∧
    (∀ x ∈ S, eval x A ^ 2 = eval x D * eval x d ^ 2) ∧ eval p D < 0

theorem Square.ring_failure (h : Square S p) {P : Variety ι} (he : P.asIdeal = equations S) :
    ¬ IsIntegrallyClosed (CoordinateRing P) := by
  obtain ⟨hp,A,d,D,⟨x,hx,hn⟩,hs,hneg⟩ := h
  have hc := subset_realLocus_iff.mpr he.le
  have heq : realPoly P (A ^ 2 - D * d ^ 2) = 0 := by
    apply realPoly_zero he
    intro y hy
    rw [map_sub,map_pow,map_mul,map_pow,hs y hy,sub_self]
  rw [map_sub,map_pow,map_mul,map_pow,sub_eq_zero] at heq
  let e := atRealPoint (hc hp)
  have hconj (w : CoordinateRing P) : (e (conjugation he w)).im = -(e w).im := by
    unfold e
    rw [atRealPoint_conj he (hc hp) w]
    exact Complex.conj_im _
  apply not_normal_of_negative_square e _ hconj (realPoly_ne (hc hx) hn)
    (realPoly_fixed he _) (realPoly_fixed he _) heq
  unfold e
  rwa [atRealPoint_realPoly,Complex.ofReal_re]

theorem Square.affine_failure (h : Square S p) {T : Set (ι → ℂ)}
    (he : vanishingIdeal ℂ T = equations S) (hi : (vanishingIdeal ℂ T).IsPrime) :
    IsDomain (Poly ι ⧸ vanishingIdeal ℂ T) ∧ ¬ IsIntegrallyClosed (Poly ι ⧸ vanishingIdeal ℂ T) :=
  ⟨(Ideal.Quotient.isDomain_iff_prime _).mpr hi,
    h.ring_failure (P := ⟨vanishingIdeal ℂ T,hi⟩) he⟩

variable {V : Set (CLine ι)} {i : ι}

theorem Generates.meets (h : Generates S V) {v : Point ι} (hv : v ∈ S) (hn : v i ≠ 0) :
    (V ∩ affineOpen i).Nonempty := by
  by_contra he
  have hz : ∀ y ∈ V, eval y.rep (X i : Poly ι) = 0 := by
    intro y hy
    rw [eval_X]
    exact Classical.byContradiction (fun hne => he ⟨y,hy,hne⟩)
  exact Complex.ofReal_ne_zero.mpr hn
    (by simpa only [eval_X,cx] using (h 1 _ (isHomogeneous_X ℂ i)).mp hz v hv)

theorem Generates.chart_failure (h : Generates S V) (hi : IsIrreducible V)
    (hs : Square (sectionSet i S) p) :
    (V ∩ affineOpen i).Nonempty ∧ IsDomain (ChartRing V i) ∧ ¬ IsIntegrallyClosed (ChartRing V i) := by
  obtain ⟨v,⟨hv,hn⟩,_⟩ := hs.1
  have hc := h.meets hv hn
  exact ⟨hc,hs.affine_failure (h.ideal i) (prime_chart hi hc)⟩

def BadChart (V : Set (CLine ι)) : Prop :=
  ∃ i, (V ∩ affineOpen i).Nonempty ∧ IsDomain (ChartRing V i) ∧ ¬ IsIntegrallyClosed (ChartRing V i)

theorem BadChart.not_normal (h : BadChart V) : ¬ Canonical.Normal V := by
  obtain ⟨i,hi,_,hn⟩ := h
  exact fun g => hn (g i hi).2

end Boundary.Normal
