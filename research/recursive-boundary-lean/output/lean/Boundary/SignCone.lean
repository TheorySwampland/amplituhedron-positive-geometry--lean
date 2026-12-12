import Boundary.Homogenize
import Boundary.ProjectiveSign

/-!
# From ordinary finite signs on a cone to homogeneous projective signs

On the chart xᵢ > 0, send the extra homogenizing variable to xᵢ. At a
representative with xᵢ = 1 the original polynomial is recovered. Positive
scaling then preserves all tests in the same clause simultaneously.
-/

noncomputable section

namespace Boundary.Affine

open Set MvPolynomial
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Homogenization.PolynomialHomogenization

variable {ι : Type}

def promote (i : ι) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  rename (fun a : Option ι => a.getD i) (homogenizeOption p p.totalDegree)

theorem promote_homogeneous (i : ι) (p : MvPolynomial ι ℝ) :
    (promote i p).IsHomogeneous p.totalDegree :=
  (homogenizeOption_isHomogeneous p _).rename_isHomogeneous

theorem eval_dehomogenized {i : ι} {x : Point ι} (h : x i = 1)
    (p : MvPolynomial (Option ι) ℝ) :
    eval (x ∘ fun a : Option ι => a.getD i) p = eval x (dehomogenizeOption ℝ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p a hp =>
    rw [map_mul,map_mul,map_mul,hp]
    cases a <;> simp [h]

theorem eval_promote {i : ι} {x : Point ι} (h : x i = 1)
    (p : MvPolynomial ι ℝ) :
    eval x (promote i p) = eval x p := by
  rw [promote,eval_rename,eval_dehomogenized h,dehomogenizeOption_homogenizeOption _ _ le_rfl]

theorem promote_signs {i : ι} {x : Point ι} (h : 0 < x i)
    (p : MvPolynomial ι ℝ) :
    (eval x (promote i p) = 0 ↔ eval ((x i)⁻¹ • x) p = 0) ∧
    (0 < eval x (promote i p) ↔ 0 < eval ((x i)⁻¹ • x) p) := by
  have he : ((x i)⁻¹ • x) i = 1 := inv_mul_cancel₀ h.ne'
  have ht := eval_promote he p
  rw [(promote_homogeneous i p).eval_smul] at ht
  have hp := pow_pos (inv_pos.mpr h) p.totalDegree
  rw [← ht,mul_eq_zero,or_iff_right hp.ne',mul_pos_iff_of_pos_left hp]
  exact ⟨Iff.rfl,Iff.rfl⟩

def positiveSection (S : Set (Point ι)) (i : ι) : Set (Point ι) :=
  {x | 0 < x i ∧ (x i)⁻¹ • x ∈ S}

theorem section_signs {S : Set (Point ι)} (hs : FiniteSigns S) (i : ι) :
    HomogeneousUnion (positiveSection S i) := by
  classical
  obtain ⟨L,hl⟩ := hs.basicUnion
  let scale := fun a : Finset (MvPolynomial ι ℝ) × Finset (MvPolynomial ι ℝ) =>
    (a.1.image (promote i), insert (X i) (a.2.image (promote i)))
  refine ⟨L.image scale,?_,?_⟩
  · intro a ha f hf
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hf with h|h
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨_,promote_homogeneous i p⟩
    · rcases Finset.mem_insert.mp h with rfl|he
      · exact ⟨_,isHomogeneous_X _ _⟩
      · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
        exact ⟨_,promote_homogeneous i p⟩
  · intro x
    simp only [positiveSection,mem_ofPred_eq,hl,Finset.exists_mem_image,scale,
      Finset.forall_mem_image,Finset.forall_mem_insert,eval_X]
    constructor
    · rintro ⟨hp,b,hb,he,ht⟩
      exact ⟨b,hb,fun p h => ((promote_signs hp p).1).mpr (he p h),hp,
        fun p h => ((promote_signs hp p).2).mpr (ht p h)⟩
    · rintro ⟨b,hb,he,hp,ht⟩
      exact ⟨hp,b,hb,fun p h => ((promote_signs hp p).1).mp (he h),
        fun p h => ((promote_signs hp p).2).mp (ht h)⟩

def sections (S : Set (Point ι)) : Set (Point ι) := ⋃ i, positiveSection S i

theorem sections_signs [Finite ι] {S : Set (Point ι)} (hs : FiniteSigns S) :
    HomogeneousUnion (sections S) := by
  classical
  let _ := Fintype.ofFinite ι
  choose L hL he using section_signs hs
  refine ⟨Finset.univ.biUnion L,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
    exact hL i a hi
  · intro x
    simp only [sections,mem_iUnion,he,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,a,ha,h⟩
      exact ⟨a,⟨i,ha⟩,h⟩
    · rintro ⟨a,⟨i,ha⟩,h⟩
      exact ⟨i,a,ha,h⟩

theorem sections_iff {S : Set (Point ι)}
    (hs : ∀ c : ℝ, c ≠ 0 → ∀ y, c • y ∈ S ↔ y ∈ S)
    {x : Point ι} (hx : x ≠ 0) :
    x ∈ S ↔ ∃ c : ℝ, c ≠ 0 ∧ c • x ≠ 0 ∧ c • x ∈ sections S := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    have he : ((x i)⁻¹ • x) i = 1 := inv_mul_cancel₀ hi
    refine ⟨_,inv_ne_zero hi,smul_ne_zero (inv_ne_zero hi) hx,
      Set.mem_iUnion.mpr ⟨i,show 0 < ((x i)⁻¹ • x) i by rw [he];exact zero_lt_one,?_⟩⟩
    rw [he,inv_one,one_smul]
    exact (hs _ (inv_ne_zero hi) x).mpr h
  · rintro ⟨c,hc,_,hy⟩
    obtain ⟨i,hp,hi⟩ := Set.mem_iUnion.mp hy
    exact (hs c hc x).mp ((hs _ (inv_ne_zero hp.ne') _).mp hi)

end Boundary.Affine
