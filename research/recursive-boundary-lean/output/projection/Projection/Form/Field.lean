import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Complex.Basic

/-!
# The top exterior power of differentials over the graph function field

Localize the polynomial differential basis. The coefficient relative to
the wedge of its differentials is a linear equivalence to the fraction
field. Its value on decomposable wedges is the determinant of the algebraic
partial derivatives.
-/

noncomputable section

namespace Boundary.Canonical.FieldForm

open Module MvPolynomial Set Set.powersetCard KaehlerDifferential

abbrev R (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev K (d : ℕ) := FractionRing (R d)
abbrev Differential (d : ℕ) := Ω[K d⁄ℂ]
abbrev Top (d : ℕ) := ⋀[K d]^d (Differential d)

variable {d : ℕ}

def embed (d : ℕ) : R d →+* K d := algebraMap _ _

theorem embed_injective : Function.Injective (embed d) := IsFractionRing.injective (R d) (K d)

theorem embed_ne {p : R d} (hp : p ≠ 0) : embed d p ≠ 0 :=
  fun h => hp (embed_injective (h.trans (map_zero _).symm))

def basis (d : ℕ) : Basis (Fin d) (K d) (Differential d) :=
  (mvPolynomialBasis ℂ (Fin d)).ofIsLocalizedModule (K d) (nonZeroDivisors (R d))
    (KaehlerDifferential.map ℂ ℂ (R d) (K d))

theorem basis_apply (i : Fin d) : basis d i = D ℂ (K d) (embed d (X i)) := by
  unfold basis embed
  rw [Basis.ofIsLocalizedModule_apply,mvPolynomialBasis_apply,map_D]

def derive (i : Fin d) : Derivation ℂ (K d) (K d) :=
  ((basis d).coord i).compDer (D ℂ (K d))

theorem derive_def (i : Fin d) (x : K d) :
    derive i x = (basis d).coord i (D ℂ (K d) x) := rfl

theorem derive_embed (i : Fin d) (p : R d) :
    derive i (embed d p) = embed d (pderiv i p) := by
  rw [derive_def,Basis.coord_apply]
  unfold embed basis
  rw [← KaehlerDifferential.map_D ℂ ℂ (R d) (K d),Basis.ofIsLocalizedModule_repr_apply,
    mvPolynomialBasis_repr_apply]

def fullIndex (d : ℕ) : Set.powersetCard (Fin d) d :=
  ofFinEmbEquiv (OrderIso.refl (Fin d)).toOrderEmbedding

theorem fullIndex_unique (s : Set.powersetCard (Fin d) d) : s = fullIndex d := by
  apply Subtype.ext
  exact (Finset.eq_univ_of_card s.val (by simp)).trans
    (Finset.eq_univ_of_card (fullIndex d).val (by simp)).symm

def coefficient (d : ℕ) : Top d →ₗ[K d] K d :=
  ((basis d).exteriorPower d).coord (fullIndex d)

theorem coefficient_wedge (v : Fin d → Differential d) :
    coefficient d (exteriorPower.ιMulti (K d) d v) =
      (Matrix.of fun i j => (basis d).coord j (v i)).det := by
  rw [coefficient,exteriorPower.basis_coord,exteriorPower.ιMultiDual_apply_ιMulti,
    fullIndex,Equiv.symm_apply_apply]
  rfl

theorem coefficient_derivatives (v : Fin d → K d) :
    coefficient d (exteriorPower.ιMulti (K d) d (fun i => D ℂ (K d) (v i))) =
      (Matrix.of fun i j => derive j (v i)).det :=
  coefficient_wedge _

theorem coefficient_injective : Function.Injective (coefficient d) := by
  intro a b h
  apply ((basis d).exteriorPower d).repr.injective
  ext i
  rw [fullIndex_unique i]
  exact h

def volume (d : ℕ) : Top d := (basis d).exteriorPower d (fullIndex d)

theorem coefficient_volume (d : ℕ) : coefficient d (volume d) = 1 := by
  rw [coefficient,volume,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]

def coefficientEquiv (d : ℕ) : Top d ≃ₗ[K d] K d :=
  LinearEquiv.ofBijective (coefficient d)
    ⟨coefficient_injective,fun z => ⟨z • volume d,by rw [map_smul,coefficient_volume,smul_eq_mul,mul_one]⟩⟩

end Boundary.Canonical.FieldForm
