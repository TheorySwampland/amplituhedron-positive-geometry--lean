import Projection.Grass.Coordinates
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# The ordinary Grassmannian and the Plücker model in every size

The fixed-rank submodule Grassmannian carries Tau Ceti's frame quotient
topology. The closed embedding below uses the ordinary topology over the
real or complex numbers. The Zariski topology is used separately in A.1.
-/

noncomputable section

namespace Boundary.Projective

open Set TauCeti TauCeti.finiteGrassmannian Projectivization Topology

attribute [local irreducible] Matrix.det

variable {k : ℕ}

section Field

variable {K : Type} [Field K]

abbrev Gr (K : Type) [Field K] (k : ℕ) := finiteGrassmannian K k (k+4)
abbrev Rows (K : Type) [Field K] (k : ℕ) := finiteFullRankFrame K k (k+4)

def encode (W : Gr K k) : Projectivization K (Labels k → K) := pad (pluckerMap W)

theorem encode_injective : Function.Injective (encode (K := K) (k := k)) :=
  pad_injective.comp pluckerMap_injective

theorem nonzero_rows (f : Rows K k) : minors (Matrix.of f.val) ≠ 0 := by
  rw [← alternating_apply,← map_zero (alternating k K)]
  exact alternating_injective.ne ((plucker_ne_zero_iff _).mpr f.property)

theorem encode_rows (f : Rows K k) :
    encode (frameSpan f) = mk K (minors (Matrix.of f.val)) (nonzero_rows f) := by
  rw [encode,pluckerMap_frameSpan,pad,map_mk,mk_eq_mk_iff']
  exact ⟨1,by rw [one_smul,← alternating_apply]; rfl⟩

def rowFrame (A : Mat k (k+4) K) (ha : minors A ≠ 0) : Rows K k :=
  ⟨A.row,linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,Matrix.finrank_span_range_row,(minors_ne_zero _).mp ha,Fintype.card_fin])⟩

theorem encode_matrix (A : Mat k (k+4) K) (ha : minors A ≠ 0) :
    encode (frameSpan (rowFrame A ha)) = mk K (minors A) ha := encode_rows _

theorem mem_range_encode (x : Projectivization K (Labels k → K)) :
    x ∈ Set.range encode ↔
      ∃ A : Mat k (k+4) K, ∃ ha : minors A ≠ 0, mk K (minors A) ha = x := by
  constructor
  · rintro ⟨W,rfl⟩
    obtain ⟨f,rfl⟩ := frameSpan_surjective W
    exact ⟨_,nonzero_rows f,(encode_rows f).symm⟩
  · rintro ⟨A,ha,rfl⟩
    exact ⟨_,encode_matrix A ha⟩

/-- Mathlib indexes this Grassmannian by the quotient rank. -/
abbrev GrMod (K : Type) [Field K] (k : ℕ) :=
  Module.Grassmannian K (Fin (k+4) → K) (k+4-k)

def moduleEquiv (K : Type) [Field K] (k : ℕ) : Gr K k ≃ GrMod K k :=
  equivModuleGrassmannian K (Nat.le_add_right k 4)

theorem moduleEquiv_submodule (W : Gr K k) :
    (moduleEquiv K k W).toSubmodule = W.val := rfl

end Field

theorem grass_eq_range (k : ℕ) : grass k = Set.range (encode (K := ℂ) (k := k)) :=
  Set.ext fun _ => (mem_range_encode _).symm

def complexEquiv (k : ℕ) : GrMod ℂ k ≃ grass k :=
  (moduleEquiv ℂ k).symm.trans
    ((Equiv.ofInjective encode encode_injective).trans ((Homeomorph.setCongr (grass_eq_range k).symm).toEquiv))

theorem complexEquiv_apply (W : GrMod ℂ k) :
    (complexEquiv k W).val = encode ((moduleEquiv ℂ k).symm W) := rfl

section Topology

variable {K : Type} [RCLike K]

theorem encode_continuous : Continuous (encode (K := K) (k := k)) :=
  (Projectivization.continuous_map alternating_injective
    (alternating k K).continuous_of_finiteDimensional).comp continuous_pluckerMap

theorem encode_closed : IsClosedEmbedding (encode (K := K) (k := k)) := by
  let _ : SeparatingDual K (Labels k → K) := ⟨fun x hx => by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨ContinuousLinearMap.proj i,hi⟩⟩
  exact encode_continuous.isClosedEmbedding encode_injective

end Topology

def complexHomeomorph (k : ℕ) : Gr ℂ k ≃ₜ grass k :=
  encode_closed.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (grass_eq_range k).symm)

end Boundary.Projective
