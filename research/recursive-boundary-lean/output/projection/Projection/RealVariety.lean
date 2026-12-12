import Boundary.ProjectiveA1
import Boundary.RealEquations
import Mathlib.Topology.NoetherianSpace
import Mathlib.RingTheory.Nullstellensatz

/-!
# Real equations for the projective closure of arbitrary real sets

Use the homogeneous Zariski topology. Linear extension of scalars changes
a chosen real representative by a complex unit. Only homogeneous vanishing,
not the actual value at a chosen representative, is invariant.
-/

noncomputable section

namespace Boundary.Projective

open Set MvPolynomial Projectivization TopologicalSpace Pivot.Plucker

variable {ι : Type}
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

theorem homogeneous_vanish {K : Type} [Field K] {v : ι → K} (hv : v ≠ 0)
    {F : MvPolynomial ι K} {d : ℕ} (hf : F.IsHomogeneous d) :
    eval (mk K v hv).rep F = 0 ↔ eval v F = 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K v hv
  change (a : K) • v = (mk K v hv).rep at ha
  rw [← ha,hf.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ a.ne_zero)]

theorem inclusion_vanish (p : RLine ι) {F : MvPolynomial ι ℂ} {d : ℕ}
    (hf : F.IsHomogeneous d) :
    eval (inclusion p).rep F = 0 ↔ eval (Complex.ofRealHom ∘ p.rep) F = 0 := by
  conv_lhs => rw [← mk_rep p,inclusion,map_mk]
  exact homogeneous_vanish _ hf

theorem closure_iff_vanish (V : Set (CLine ι)) (x : CLine ι) :
    x ∈ closure V ↔ ∀ d : ℕ, ∀ F : MvPolynomial ι ℂ, F.IsHomogeneous d →
      (∀ y ∈ V, eval y.rep F = 0) → eval x.rep F = 0 := by
  rw [mem_closure_iff]
  constructor
  · intro h d F hf hv
    by_contra hn
    obtain ⟨y,hy,hyV⟩ := h (nonzeroSet F)
      (fun _ hp => ⟨d,F,hf,hp,Subset.rfl⟩) hn
    exact hy (hv y hyV)
  · intro h U hu hx
    obtain ⟨d,F,hf,hn,hs⟩ := hu x hx
    by_contra he
    exact hn (h d F hf (fun y hy => by
      by_contra hny
      exact he ⟨y,hs hny,hy⟩))

def realEquations (S : Set (RLine ι)) : Set (MvPolynomial ι ℝ) :=
  {F | (∃ d, F.IsHomogeneous d) ∧ ∀ p ∈ S, eval p.rep F = 0}

theorem real_closure_iff (S : Set (RLine ι)) (x : CLine ι) :
    x ∈ closure (inclusion '' S) ↔
      ∀ p ∈ realEquations S, eval x.rep (MvPolynomial.map Complex.ofRealHom p) = 0 := by
  rw [closure_iff_vanish]
  constructor
  · rintro h p ⟨⟨d,hp⟩,hv⟩
    apply h d _ (hp.map Complex.ofRealHom)
    rintro _ ⟨y,hy,rfl⟩
    rw [inclusion_vanish _ (hp.map _),← MvPolynomial.map_eval,hv y hy,map_zero]
  · intro h d F hf hv
    obtain ⟨p,q,hp,hq,he⟩ := split_coefficients hf
    have hs (y : RLine ι) (hy : y ∈ S) : eval y.rep p = 0 ∧ eval y.rep q = 0 := by
      have hz := (inclusion_vanish y hf).mp (hv _ ⟨y,hy,rfl⟩)
      rw [he,map_add,map_mul,eval_C,← MvPolynomial.map_eval,← MvPolynomial.map_eval] at hz
      exact ⟨by simpa using congrArg Complex.re hz,by simpa using congrArg Complex.im hz⟩
    rw [he,map_add,map_mul,h p ⟨⟨_,hp⟩,fun y hy => (hs y hy).1⟩,
      h q ⟨⟨_,hq⟩,fun y hy => (hs y hy).2⟩,mul_zero,add_zero]

theorem closure_defined [Finite ι] (S : Set (RLine ι)) :
    definedOverReal (closure (inclusion '' S)) := by
  obtain ⟨E,hE,he⟩ := finite_vanishing (realEquations S)
  exact ⟨E,fun p hp => (hE hp).1,fun x =>
    (real_closure_iff S x).trans (he ((eval x.rep).comp (MvPolynomial.map Complex.ofRealHom)))⟩

/-- An increasing sequence of opens gives an increasing sequence of ideals.
It is enough here to use the chosen representatives of the complementary sets. -/
theorem noetherian [Finite ι] : NoetherianSpace (CLine ι) := by
  let I (U : Opens (CLine ι)) := vanishingIdeal ℂ ((fun p : CLine ι => p.rep) '' (U : Set (CLine ι))ᶜ)
  have hs : StrictMono I := by
    intro U V h
    refine lt_of_le_not_ge (vanishingIdeal_anti_mono (image_mono (compl_subset_compl.mpr h.le))) ?_
    intro hI
    apply h.not_ge
    intro x hx
    by_contra hn
    obtain ⟨d,F,_,hxF,hF⟩ := V.isOpen x hx
    have hm : F ∈ I V := by
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨y,hy,rfl⟩
      by_contra he
      exact hy (hF he)
    exact hxF (mem_vanishingIdeal_iff.mp (hI hm) _ ⟨x,hn,rfl⟩)
  exact hs.wellFoundedGT

theorem finite_components [Finite ι] (V : Set (CLine ι)) :
    (irreducibleComponents V).Finite := by
  let _ : NoetherianSpace (CLine ι) := noetherian
  exact NoetherianSpace.finite_irreducibleComponents

end Boundary.Projective
