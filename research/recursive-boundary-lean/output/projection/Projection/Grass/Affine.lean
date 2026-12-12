import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Topology.KrullDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dimension of complex affine point space

Use affine principal opens directly. Vanishing ideals and zero loci
give opposite order isomorphisms between irreducible closed sets and
prime ideals. Thus the dimension counts chains of actual closed point sets.
-/

noncomputable section

namespace Boundary.Projective.AffineSpace

open Set TopologicalSpace MvPolynomial

variable {ι : Type}

def basic (F : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x | eval x F ≠ 0}

@[instance_reducible] def topology (ι : Type) : TopologicalSpace (ι → ℂ) where
  IsOpen U := ∀ x ∈ U, ∃ F : MvPolynomial ι ℂ, x ∈ basic F ∧ basic F ⊆ U
  isOpen_univ := fun _ _ => ⟨1,by simp [basic],subset_univ _⟩
  isOpen_inter := by
    intro U V hu hv x hx
    obtain ⟨f,hf,hs⟩ := hu x hx.1
    obtain ⟨g,hg,ht⟩ := hv x hx.2
    have he : basic (f * g) = basic f ∩ basic g := by
      ext y
      simp only [basic,mem_inter_iff,mem_ofPred_eq,map_mul,mul_ne_zero_iff]
    exact ⟨_,he ▸ (show x ∈ basic f ∩ basic g from ⟨hf,hg⟩),he ▸ inter_subset_inter hs ht⟩
  isOpen_sUnion := by
    rintro u hu x ⟨U,hU,hx⟩
    obtain ⟨f,hf,hs⟩ := hu U hU x hx
    exact ⟨_,hf,hs.trans (subset_sUnion_of_mem hU)⟩

local instance {ι : Type} : TopologicalSpace (ι → ℂ) := topology ι

theorem open_basic (F : MvPolynomial ι ℂ) : IsOpen (basic F) :=
  fun _ h => ⟨_,h,Subset.rfl⟩

theorem closed_zero (I : Ideal (MvPolynomial ι ℂ)) : IsClosed (zeroLocus ℂ I) := by
  apply isOpen_compl_iff.mp
  intro x hx
  change ¬ ∀ p ∈ I, eval x p = 0 at hx
  push Not at hx
  obtain ⟨p,hp,hn⟩ := hx
  exact ⟨p,hn,fun y hy ht => hy (ht p hp)⟩

theorem recover_closed {S : Set (ι → ℂ)} (hs : IsClosed S) :
    zeroLocus ℂ (vanishingIdeal ℂ S) = S := by
  refine Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le S)
  intro x hx
  by_contra he
  obtain ⟨p,hp,ht⟩ := hs.isOpen_compl x he
  exact hp (hx p (fun y hy => Classical.byContradiction fun h => ht h hy))

theorem prime_ideal {S : Set (ι → ℂ)} (hi : IsIrreducible S) :
    (vanishingIdeal ℂ S).IsPrime := by
  have hh {p : MvPolynomial ι ℂ} (h : p ∉ vanishingIdeal ℂ S) : (S ∩ basic p).Nonempty := by
    rw [mem_vanishingIdeal_iff] at h
    push Not at h
    obtain ⟨y,hy,ht⟩ := h
    exact ⟨y,hy,ht⟩
  refine ⟨fun he => ?_,fun {a b} h => ?_⟩
  · obtain ⟨x,hx⟩ := hi.nonempty
    have h1 : (1 : MvPolynomial ι ℂ) ∈ vanishingIdeal ℂ S := by rw [he];trivial
    exact one_ne_zero ((map_one _).symm.trans (h1 x hx))
  · by_contra! he
    obtain ⟨x,hx,ha,hb⟩ := hi.2 _ _ (open_basic _) (open_basic _) (hh he.1) (hh he.2)
    have hz : eval x (a * b) = 0 := h x hx
    rw [map_mul] at hz
    exact mul_ne_zero ha hb hz

variable [Finite ι]

theorem irreducible_zero (P : PrimeSpectrum (MvPolynomial ι ℂ)) :
    IsIrreducible (zeroLocus ℂ P.asIdeal) := by
  have hI : vanishingIdeal ℂ (zeroLocus ℂ P.asIdeal) = P.asIdeal := by simp
  constructor
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,vanishingIdeal_empty] at hI
    exact P.isPrime.ne_top hI.symm
  · rintro U V hu hv ⟨x,hx,hux⟩ ⟨y,hy,hvy⟩
    obtain ⟨a,ha,hs⟩ := hu x hux
    obtain ⟨b,hb,ht⟩ := hv y hvy
    by_contra he
    have hn : a * b ∈ vanishingIdeal ℂ (zeroLocus ℂ P.asIdeal) := by
      intro z hz
      change eval z (a * b) = 0
      rw [map_mul]
      exact Classical.byContradiction fun h =>
        he ⟨z,hz,hs (mul_ne_zero_iff.mp h).1,ht (mul_ne_zero_iff.mp h).2⟩
    rw [hI] at hn
    exact (P.isPrime.mem_or_mem hn).elim (fun h => ha (hx a h)) (fun h => hb (hy b h))

def closedIso (ι : Type) [Finite ι] :
    IrreducibleCloseds (ι → ℂ) ≃o (PrimeSpectrum (MvPolynomial ι ℂ))ᵒᵈ where
  toFun S := OrderDual.toDual ⟨vanishingIdeal ℂ S.carrier,prime_ideal S.isIrreducible'⟩
  invFun P := ⟨_,irreducible_zero (OrderDual.ofDual P),closed_zero _⟩
  left_inv S := IrreducibleCloseds.ext (recover_closed S.isClosed')
  right_inv P := by
    apply OrderDual.ofDual.injective
    apply PrimeSpectrum.ext
    change vanishingIdeal ℂ (zeroLocus ℂ (OrderDual.ofDual P).asIdeal) = _
    simp
  map_rel_iff' := by
    intro S T
    change vanishingIdeal ℂ T.carrier ≤ vanishingIdeal ℂ S.carrier ↔ S.carrier ⊆ T.carrier
    refine ⟨fun h => ?_,vanishingIdeal_anti_mono⟩
    exact (recover_closed S.isClosed').ge.trans
      ((zeroLocus_anti_mono h).trans (recover_closed T.isClosed').le)

theorem dimension (ι : Type) [Finite ι] : topologicalKrullDim (ι → ℂ) = Nat.card ι := by
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso (closedIso ι),
    Order.krullDim_orderDual,← ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add]

end Boundary.Projective.AffineSpace
