import Projection.RealVariety
import Projection.Coordinate
import Boundary.Homogenize

/-!
# Testing the actual affine coordinate ring with real generators

Homogenize a polynomial in the chart coordinates and multiply once by
the pivot coordinate. This extends its zero test across the complement.
The real generating set need only determine homogeneous vanishing.
-/

noncomputable section

namespace Boundary.Normal

open Set Projective Canonical Projectivization MvPolynomial Boundary.Affine
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Homogenization.PolynomialHomogenization

variable {ι : Type} {i : ι} {V : Set (CLine ι)} {S : Set (Point ι)}
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

def Generates (S : Set (Point ι)) (V : Set (CLine ι)) : Prop :=
  ∀ d : ℕ, ∀ F : Poly ι, F.IsHomogeneous d →
    ((∀ y ∈ V, eval y.rep F = 0) ↔ ∀ v ∈ S, eval (cx v) F = 0)

def sectionAt (i : ι) (v : Point ι) : Point ι := (v i)⁻¹ • v

def sectionSet (i : ι) (S : Set (Point ι)) : Set (Point ι) :=
  sectionAt i '' {v ∈ S | v i ≠ 0}

theorem complex_sectionAt (i : ι) (v : Point ι) :
    cx (sectionAt i v) = ((cx v) i)⁻¹ • cx v := by
  funext j
  simp [sectionAt,cx]

theorem eval_normalized {x : ι → ℂ} (hi : x i = 1)
    (f : MvPolynomial (Option ι) ℂ) :
    eval (x ∘ fun a : Option ι => a.getD i) f = eval x (dehomogenizeOption ℂ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p a hp =>
    rw [map_mul,map_mul,map_mul,hp]
    cases a <;> simp [hi]

theorem homogeneous_test (i : ι) (p : Poly ι) :
    ∃ d : ℕ, ∃ F : Poly ι, F.IsHomogeneous d ∧
      ∀ v, eval v F = 0 ↔ (v i ≠ 0 → eval ((v i)⁻¹ • v) p = 0) := by
  let G : Poly ι := rename (fun a : Option ι => a.getD i) (homogenizeOption p p.totalDegree)
  have hg : G.IsHomogeneous p.totalDegree :=
    (homogenizeOption_isHomogeneous _ _).rename_isHomogeneous
  refine ⟨_,_,(isHomogeneous_X ℂ i).mul hg,fun v => ?_⟩
  rw [map_mul,eval_X]
  by_cases hi : v i = 0
  · simp [hi]
  have he : ((v i)⁻¹ • v) i = 1 := inv_mul_cancel₀ hi
  have ht : eval ((v i)⁻¹ • v) G = eval ((v i)⁻¹ • v) p := by
    unfold G; rw [eval_rename,eval_normalized he,dehomogenizeOption_homogenizeOption _ _ le_rfl]
  rw [← ht,hg.eval_smul,mul_eq_zero,mul_eq_zero,or_iff_right hi,
    or_iff_right (pow_ne_zero _ (inv_ne_zero hi))]
  simp [hi]

theorem chart_iff (i : ι) (p : Poly ι) :
    p ∈ vanishingIdeal ℂ (affinePart V i) ↔
      ∀ y ∈ V, y.rep i ≠ 0 → eval ((y.rep i)⁻¹ • y.rep) p = 0 := by
  have he (y : CLine ι) : affine i y = (y.rep i)⁻¹ • y.rep := by
    funext j
    rw [affine,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  constructor
  · intro h y hy hn
    rw [← he]
    exact h _ ⟨y,⟨hy,hn⟩,rfl⟩
  · rintro h _ ⟨y,⟨hy,hn⟩,rfl⟩
    rw [he]
    exact h y hy hn

theorem Generates.ideal (h : Generates S V) (i : ι) :
    vanishingIdeal ℂ (affinePart V i) = equations (sectionSet i S) := by
  ext p
  obtain ⟨d,F,hf,he⟩ := homogeneous_test i p
  rw [chart_iff,mem_equations]
  have hl : (∀ y ∈ V, y.rep i ≠ 0 → eval ((y.rep i)⁻¹ • y.rep) p = 0) ↔
      ∀ v ∈ S, eval (cx v) F = 0 := by
    simp_rw [← he]
    exact h d F hf
  rw [hl]
  constructor
  · rintro ht _ ⟨v,⟨hv,hn⟩,rfl⟩
    rw [complex_sectionAt]
    exact (he _).mp (ht _ hv) (Complex.ofReal_ne_zero.mpr hn)
  · intro ht v hv
    apply (he _).mpr
    intro hn
    rw [← complex_sectionAt]
    exact ht _ ⟨v,⟨hv,Complex.ofReal_ne_zero.mp hn⟩,rfl⟩

theorem polynomial_open (i : ι) (p : Poly ι) :
    IsOpen {y : CLine ι | y.rep i ≠ 0 ∧ eval ((y.rep i)⁻¹ • y.rep) p ≠ 0} := by
  obtain ⟨d,F,hf,he⟩ := homogeneous_test i p
  intro y hy
  refine ⟨d,F,hf,fun hn => hy.2 ((he _).mp hn hy.1),?_⟩
  intro z hz
  have ht := mt (he z.rep).mpr hz
  exact not_imp.mp ht

theorem prime_chart (hi : IsIrreducible V) (hn : (V ∩ affineOpen i).Nonempty) :
    (vanishingIdeal ℂ (affinePart V i)).IsPrime := by
  have hp {p : Poly ι} (h : p ∉ vanishingIdeal ℂ (affinePart V i)) :
      (V ∩ {y | y.rep i ≠ 0 ∧ eval ((y.rep i)⁻¹ • y.rep) p ≠ 0}).Nonempty := by
    rw [chart_iff] at h
    push Not at h
    obtain ⟨y,hy,ht,hp⟩ := h
    exact ⟨y,hy,ht,hp⟩
  refine ⟨fun e => ?_,fun {a b} h => ?_⟩
  · obtain ⟨y,hy,ht⟩ := hn
    have h1 := (chart_iff (V := V) i 1).mp (by rw [e];trivial) y hy ht
    exact one_ne_zero ((map_one _).symm.trans h1)
  · by_contra! he
    obtain ⟨y,hy,⟨ht,ha⟩,_,hb⟩ := hi.2 _ _ (polynomial_open i a)
      (polynomial_open i b) (hp he.1) (hp he.2)
    have hz := (chart_iff i _).mp h y hy ht
    rw [map_mul] at hz
    exact mul_ne_zero ha hb hz

end Boundary.Normal
