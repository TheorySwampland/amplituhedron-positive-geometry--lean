import Projection.Normal.Square
import Boundary.NonNormal

/-!
# Retain the real polynomials before localizing

The clearing of denominators follows Boundary.RationalSquare. Keep the
three polynomials, the global relation and a witness for the denominator.
Only this stronger output needs to be transported to projective coordinates.
-/

noncomputable section

namespace Boundary.Normal

open Boundary.Affine Transversal QuotientEquation Set Filter Topology MvPolynomial
open Reach (Leaf)

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

variable {ι : Type} {P : Variety ι} {T : Set (Point ι)} {p : Point ι}
  {G F D : Point ι → ℝ}

theorem real_witness (hP : P.asIdeal = equations T) {f : MvPolynomial ι ℝ}
    (h : realPoly P f ≠ 0) : ∃ x ∈ realLocus P, eval x f ≠ 0 := by
  by_contra! he
  exact h (realPoly_zero hP fun x hx => he x ((subset_realLocus_iff.mpr hP.le) hx))

theorem simultaneous (hP : P.asIdeal = equations T) {A B : MvPolynomial ι ℝ}
    (ha : ∃ x ∈ realLocus P, eval x A ≠ 0) (hb : ∃ y ∈ realLocus P, eval y B ≠ 0) :
    ∃ x ∈ realLocus P, eval x A ≠ 0 ∧ eval x B ≠ 0 := by
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨y,hy,hb⟩ := hb
  have hn : realPoly P (A * B) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (realPoly_ne hx ha) (realPoly_ne hy hb)
  obtain ⟨z,hz,h⟩ := real_witness hP hn
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨z,hz,h⟩

theorem pencil_certificate (hP : P.asIdeal = equations T) (hp : p ∈ realLocus P)
    {i : ι} (hx : ∃ x ∈ T, x i ≠ 0) (hg : RatOn univ G) (hgp : G p ≠ 0)
    (hf : RatOn {x | G x ≠ 0} F) (hD : RatOn {x | G x ≠ 0} D)
    (hs : ∀ x ∈ T, G x ≠ 0 → F x ^ 2 = D x * (x i) ^ 2) (hn : D p < 0) :
    Square (realLocus P) p := by
  obtain ⟨r,s,hrs⟩ := hg
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,e,hce⟩ := hD
  obtain ⟨x,hx,hxi⟩ := hx
  have hxP : x ∈ realLocus P := (subset_realLocus_iff.mpr hP.le) hx
  have hd : realPoly P (X i * b) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (realPoly_ne hxP (by rwa [eval_X])) (realPoly_ne hp (hab p hgp).1)
  have hr : realPoly P r ≠ 0 := by
    apply realPoly_ne hp
    intro hr
    exact hgp (by rw [(hrs p trivial).2,hr,zero_div])
  have hn' : eval p (c * e) < 0 := by
    obtain ⟨he,ht⟩ := hce p hgp
    rw [map_mul, ← (eq_div_iff he).mp ht, mul_assoc, ← pow_two]
    exact mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero he)
  let A := a * e
  let d := X i * b
  let E := c * e
  have h0 : realPoly P (r * (A ^ 2 - E * d ^ 2)) = 0 := by
    apply realPoly_zero hP
    intro y hy
    rw [map_mul]
    by_cases hyG : G y = 0
    · obtain ⟨hs',he'⟩ := hrs y trivial
      rw [← (eq_div_iff hs').mp he', hyG, zero_mul, zero_mul]
    obtain ⟨hb,hf'⟩ := hab y hyG
    obtain ⟨he,hD'⟩ := hce y hyG
    apply mul_eq_zero_of_right
    simp only [A,d,E,map_sub,map_mul,map_pow,eval_X,← (eq_div_iff hb).mp hf',
      ← (eq_div_iff he).mp hD']
    linear_combination (eval y b) ^ 2 * (eval y e) ^ 2 * (hs y hy hyG)
  rw [map_mul, map_sub, map_pow, map_mul (realPoly P) E (d ^ 2), map_pow] at h0
  have h1 : realPoly P A ^ 2 = realPoly P E * realPoly P d ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hr)
  refine ⟨hp,A,d,E,real_witness hP hd,?_,hn'⟩
  intro y hy
  have he := congrArg (atRealPoint hy) h1
  rw [map_pow (atRealPoint hy),map_mul (atRealPoint hy),map_pow (atRealPoint hy),atRealPoint_realPoly,atRealPoint_realPoly,
    atRealPoint_realPoly] at he
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_pow];exact he)

theorem certificate_of_generators {Q : Variety Idx} {q : Coord} {u v : Leaf} {R : Set Coord}
    (hQ : Q.asIdeal = equations R) (hp : q ∈ realLocus Q)
    (hr : ∀ y ∈ R, FourLeafRows u v y) (hv : Valid (bottomExt q) u v) :
    Square (realLocus Q) q := by
  have hne : R.Nonempty := by
    by_contra hn
    apply Q.isPrime.ne_top
    rw [hQ,equations,Set.not_nonempty_iff_eq_empty.mp hn,image_empty,vanishingIdeal_empty]
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := exists_top_coord (hr x hx)
  obtain ⟨hf,hD⟩ := rational_pencil u v i
  have hg : gate u v q ≠ 0 := gate_ne.mpr ⟨hv.h3,hv.h4⟩
  refine pencil_certificate (i := (i.castAdd 2,0)) hQ hp ⟨x,hx,hi⟩
    (rat_gate u v) hg hf hD ?_ hv.hdisc
  intro y hy hgy
  exact pencil_square ((hr y hy).equations (gate_ne.mp hgy) i)

open Pivot FourStep

theorem fourth_square {Z : Data} (hZ : Positive Z) (ho : OpenData Z Reach.graph₀)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) :
    Square (realLocus ((physicalWindow hZ).face walls)) referencePoint := by
  have hP := ((physicalWindow hZ).face_equations walls).trans (congrArg equations (fourth_patch_eq hZ))
  have hp := referencePoint_mem_of_eventually (hc.mono fun _ h => closed_graph_mem hZ h)
  refine certificate_of_generators hP hp ?_ ho.valid_referencePoint
  rintro _ ⟨a,b,x,_,h,rfl⟩
  exact fourLeafRows_normalized_sparse hZ h

end Boundary.Normal
