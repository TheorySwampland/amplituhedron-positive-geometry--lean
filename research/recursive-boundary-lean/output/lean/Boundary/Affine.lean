import Boundary.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# ABL Appendix A.1 in an affine chart

Use all real points of the complex variety. All closures and interiors of
regions are Euclidean and relative to that real locus. For the algebraic
boundary use instead the ideal of *complex* polynomials vanishing on those
real boundary points. Minimal primes select its irreducible components.
-/

noncomputable section

open Set MvPolynomial Topology Filter

namespace Boundary.Affine

abbrev Point (ι : Type) := ι → ℝ
abbrev Poly (ι : Type) := MvPolynomial ι ℂ
abbrev Variety (ι : Type) := PrimeSpectrum (Poly ι)

variable {ι : Type}

def cx (x : Point ι) : ι → ℂ := fun i => (x i : ℂ)

/-- The affine complex Zariski closure is the zero locus of this ideal. -/
def equations (S : Set (Point ι)) : Ideal (Poly ι) :=
  vanishingIdeal ℂ (cx '' S)

theorem mem_equations {S : Set (Point ι)} {p : Poly ι} :
    p ∈ equations S ↔ ∀ x ∈ S, eval (cx x) p = 0 := by
  constructor
  · exact fun h x hx => h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- The whole real locus, including real points of smaller local dimension. -/
def realLocus (P : Variety ι) : Set (Point ι) :=
  cx ⁻¹' zeroLocus ℂ P.asIdeal

theorem mem_realLocus {P : Variety ι} {x : Point ι} :
    x ∈ realLocus P ↔ ∀ p ∈ P.asIdeal, eval (cx x) p = 0 := Iff.rfl

theorem subset_realLocus_iff {P : Variety ι} {S : Set (Point ι)} :
    S ⊆ realLocus P ↔ P.asIdeal ≤ equations S := by
  constructor
  · intro h p hp
    exact mem_equations.mpr fun x hx => mem_realLocus.mp (h hx) p hp
  · intro h x hx
    exact mem_realLocus.mpr fun p hp => mem_equations.mp (h hp) x hx

theorem realLocus_anti {P Q : Variety ι} (h : P ≤ Q) : realLocus Q ⊆ realLocus P :=
  fun _ hx => mem_realLocus.mpr fun p hp => mem_realLocus.mp hx p (h hp)

/-- The dimension of the affine complex variety, by chains of prime ideals. -/
def dim (P : Variety ι) := Order.coheight P

/-- Relative interior in `A`, in ambient-set notation. -/
def ri {α : Type*} [TopologicalSpace α] (A S : Set α) : Set α :=
  {x | x ∈ A ∧ S ∈ 𝓝[A] x}

def boundary (P : Variety ι) (S : Set (Point ι)) : Set (Point ι) :=
  S \ ri (realLocus P) S

/-- Euclidean closure in the child of the relative interior of its intersection
with the actual parent boundary. -/
def induced (P : Variety ι) (S : Set (Point ι)) (Q : Variety ι) : Set (Point ι) :=
  realLocus Q ∩ closure (ri (realLocus Q) (realLocus Q ∩ boundary P S))

/-- No equation-based replacement for the boundary is used here. -/
def Component (P : Variety ι) (S : Set (Point ι)) (Q : Variety ι) : Prop :=
  (equations (boundary P S)).IsMinimalPrime Q.asIdeal ∧ dim Q + 1 = dim P

/-- A finite Boolean combination of polynomial sign conditions, in truth-table form.
The values of the signs determine membership on the ambient real affine space. -/
def FiniteSigns (S : Set (Point ι)) : Prop :=
  ∃ L : Finset (MvPolynomial ι ℝ), ∀ x y : Point ι,
    (∀ p ∈ L, (0 < eval x p ↔ 0 < eval y p) ∧ (eval x p < 0 ↔ eval y p < 0)) →
    (x ∈ S ↔ y ∈ S)

/-- The local requirements inherited by any pair satisfying A.1. An empty
intersection with an affine chart is allowed. -/
structure RegularRegion (P : Variety ι) (S : Set (Point ι)) (n : ℕ) : Prop where
  dimension : dim P = n
  subset : S ⊆ realLocus P
  signs : FiniteSigns S
  closed : IsClosed S
  denseInterior : realLocus P ∩ closure (ri (realLocus P) S) = S
  chart : Nonempty (ChartedSpace (Fin n → ℝ) (ri (realLocus P) S))

/-- Necessary A.1 and P1 conditions. Orientations, normality and rational forms
are omitted. This is not a definition of positive geometry. -/
def Required : ℕ → Variety ι → Set (Point ι) → Prop
  | 0, P, S => RegularRegion P S 0
  | n + 1, P, S => RegularRegion P S (n + 1) ∧
      ∀ Q : Variety ι, Component P S Q → Required n Q (induced P S Q)

theorem Required.region {n : ℕ} {P : Variety ι} {S : Set (Point ι)}
    (h : Required n P S) : RegularRegion P S n := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem Required.descend {n : ℕ} {P Q : Variety ι} {S : Set (Point ι)}
    (h : Required (n + 1) P S) (hc : Component P S Q) :
    Required n Q (induced P S Q) := h.2 Q hc

end Boundary.Affine
