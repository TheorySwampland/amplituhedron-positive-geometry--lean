import Boundary.Affine
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Interpreting the selected prime and its dimension

The component of the scheme-theoretic Zariski closure is an actual member
of Mathlib's set of irreducible components. The dimension equals the
Krull dimension of the complex affine coordinate ring. Real points still
enter through the ideal of the real Euclidean boundary.
-/

noncomputable section

namespace Boundary.Affine

open Set PrimeSpectrum
open scoped Ideal.Quotient

variable {ι : Type}

theorem coordinate_ring_dimension (P : Variety ι) :
    ringKrullDim (Poly ι ⧸ P.asIdeal) = (dim P : WithBot ℕ∞) := by
  rw [ringKrullDim_quotient, dim, Order.coheight_eq_krullDim_Ici]
  rfl

def geometricTrace (I : Ideal (Poly ι)) (P : Variety ι) :
    Set (zeroLocus (I : Set (Poly ι))) := {x | P ≤ x.val}

theorem trace_irreducible {I : Ideal (Poly ι)} {P : Variety ι} (h : I ≤ P.asIdeal) :
    IsIrreducible (geometricTrace I P) := by
  let p : zeroLocus (I : Set (Poly ι)) := ⟨P,h⟩
  have he : closure ({p} : Set (zeroLocus (I : Set (Poly ι)))) = geometricTrace I P := by
    ext x
    rw [closure_subtype, image_singleton, PrimeSpectrum.closure_singleton]
    rfl
  rw [← he]
  exact isIrreducible_singleton.closure

theorem minimal_iff_irreducible_component (I : Ideal (Poly ι)) (Q : Variety ι) :
    I.IsMinimalPrime Q.asIdeal ↔ I ≤ Q.asIdeal ∧
      geometricTrace I Q ∈ irreducibleComponents (zeroLocus (I : Set (Poly ι))) := by
  constructor
  · intro h
    refine ⟨h.le, trace_irreducible h.le, ?_⟩
    intro T ht hT
    let U : Set (Variety ι) := Subtype.val '' T
    have hi : IsIrreducible U := ht.image _ continuous_subtype_val.continuousOn
    have hp := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hi
    have hl : I ≤ vanishingIdeal U := by
      intro p hpi
      apply (PrimeSpectrum.mem_vanishingIdeal U p).mpr
      rintro _ ⟨x, -, rfl⟩
      exact x.property hpi
    have hq : Q ∈ U := ⟨⟨Q,h.le⟩, hT (show Q ≤ Q from le_rfl), rfl⟩
    have hle : vanishingIdeal U ≤ Q.asIdeal :=
      fun p hp' => (PrimeSpectrum.mem_vanishingIdeal U p).mp hp' Q hq
    have hh := h.2 ⟨hp,hl⟩ hle
    intro x hx
    exact fun p hp' => (PrimeSpectrum.mem_vanishingIdeal U p).mp (hh hp') _ ⟨x,hx,rfl⟩
  · rintro ⟨hle, hc⟩
    refine ⟨⟨Q.isPrime,hle⟩, ?_⟩
    intro J hJ hJQ
    let R : Variety ι := ⟨J,hJ.1⟩
    have hs : geometricTrace I Q ⊆ geometricTrace I R := fun _ hx =>
      (show R ≤ Q from hJQ).trans hx
    have he := hc.2 (trace_irreducible (P := R) hJ.2) hs
    let r : zeroLocus (I : Set (Poly ι)) := ⟨R,hJ.2⟩
    exact show r ∈ geometricTrace I Q from he (show r ∈ geometricTrace I R from (le_rfl : R ≤ R))

/-- The condition uses the whole boundary ideal in the ambient chart. -/
theorem Component.spectrum {P Q : Variety ι} {S : Set (Point ι)} (h : Component P S Q) :
    let I := equations (boundary P S)
    geometricTrace I Q ∈ irreducibleComponents (zeroLocus (I : Set (Poly ι))) ∧
      ringKrullDim (Poly ι ⧸ Q.asIdeal) + 1 = ringKrullDim (Poly ι ⧸ P.asIdeal) := by
  refine ⟨((minimal_iff_irreducible_component _ _).mp h.1).2, ?_⟩
  rw [coordinate_ring_dimension, coordinate_ring_dimension, ← h.2]
  rfl

end Boundary.Affine
