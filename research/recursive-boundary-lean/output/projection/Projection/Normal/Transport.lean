import Projection.Normal.Pencil

/-!
# Transport of the obstruction through a polynomial parametrization

A linear form on the homogeneous coordinates recovers the constant one,
and other linear forms recover all input coordinates. Lift the three
polynomials with degrees 2N, N and 2N, respectively. The relation stays
homogeneous and the negative value is rescaled by an even power.
-/

noncomputable section

namespace Boundary.Normal

open Set MvPolynomial Boundary.Affine

variable {ι κ : Type} {f : Point ι → Point κ}

structure PolynomialFrame (f : Point ι → Point κ) : Prop where
  polynomial : ∀ i, ∃ p : MvPolynomial ι ℝ, ∀ x, f x i = eval x p
  unit : ∃ u : MvPolynomial κ ℝ, u.IsHomogeneous 1 ∧ ∀ x, eval (f x) u = 1
  recover : ∀ i, ∃ p : MvPolynomial κ ℝ, p.IsHomogeneous 1 ∧ ∀ x, eval (f x) p = x i

theorem PolynomialFrame.nonzero (h : PolynomialFrame f) (x : Point ι) : f x ≠ 0 := by
  obtain ⟨u,hu,he⟩ := h.unit
  intro hz
  have e := hu.eval_smul (0 : ℝ) (f x)
  rw [zero_smul,← hz,he,zero_pow (by decide : 1 ≠ 0),zero_mul] at e
  exact one_ne_zero e

theorem PolynomialFrame.lift (h : PolynomialFrame f) (a : MvPolynomial ι ℝ) :
    ∃ d : ℕ, ∃ A : MvPolynomial κ ℝ, A.IsHomogeneous d ∧ ∀ x, eval (f x) A = eval x a := by
  obtain ⟨u,hu,he⟩ := h.unit
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,fun x => by rw [eval_C,eval_C]⟩
  | add a b ha hb =>
    obtain ⟨d,F,hF,eF⟩ := ha
    obtain ⟨e,G,hG,eG⟩ := hb
    have hd : (u ^ d).IsHomogeneous d := by simpa using hu.pow d
    have hj : (u ^ e).IsHomogeneous e := by simpa using hu.pow e
    refine ⟨d + e,F * u ^ e + u ^ d * G,(hF.mul hj).add (hd.mul hG),fun x => ?_⟩
    simp only [map_add,map_mul,map_pow,he,one_pow,mul_one,one_mul,eF,eG]
  | mul_X a i ha =>
    obtain ⟨d,F,hF,eF⟩ := ha
    obtain ⟨G,hG,eG⟩ := h.recover i
    refine ⟨d+1,F * G,hF.mul hG,fun x => ?_⟩
    rw [map_mul,map_mul,eF,eG,eval_X]

theorem PolynomialFrame.raise (h : PolynomialFrame f) (a : MvPolynomial ι ℝ) :
    ∃ d : ℕ, ∀ n ≥ d, ∃ A : MvPolynomial κ ℝ, A.IsHomogeneous n ∧
      ∀ x, eval (f x) A = eval x a := by
  obtain ⟨u,hu,he⟩ := h.unit
  obtain ⟨d,F,hf,hh⟩ := h.lift a
  refine ⟨d,fun n hn => ⟨F * u ^ (n - d),?_,fun x => ?_⟩⟩
  · simpa only [one_mul,mul_one,Nat.add_sub_of_le hn] using hf.mul (hu.pow (n - d))
  · rw [map_mul,map_pow,he,one_pow,mul_one,hh]

theorem PolynomialFrame.section_eval {n : ℕ} {p : MvPolynomial ι ℝ}
    {P : MvPolynomial κ ℝ} (hp : P.IsHomogeneous n) (he : ∀ x, eval (f x) P = eval x p)
    (i : κ) (x : Point ι) :
    eval (sectionAt i (f x)) P = (f x i)⁻¹ ^ n * eval x p := by
  rw [sectionAt,hp.eval_smul,he]

theorem Square.transport {V : Variety ι} {T : Set (Point ι)} {p : Point ι}
    (h : Square (realLocus V) p) (hV : V.asIdeal = equations T)
    (hf : PolynomialFrame f) {i : κ} (hi : f p i ≠ 0) :
    Square (sectionSet i (f '' realLocus V)) (sectionAt i (f p)) := by
  obtain ⟨hp,A,d,D,hd,hs,hn⟩ := h
  obtain ⟨a,ha⟩ := hf.raise A
  obtain ⟨b,hb⟩ := hf.raise d
  obtain ⟨c,hc⟩ := hf.raise D
  let n := a + b + c
  obtain ⟨F,hF,eF⟩ := ha (n * 2) (by unfold n; omega)
  obtain ⟨G,hG,eG⟩ := hb n (by unfold n; omega)
  obtain ⟨H,hH,eH⟩ := hc (n * 2) (by unfold n; omega)
  refine ⟨⟨_,⟨⟨p,hp,rfl⟩,hi⟩,rfl⟩,F,G,H,?_,?_,?_⟩
  · obtain ⟨g,hg⟩ := hf.polynomial i
    obtain ⟨y,hy,hy1,hy2⟩ := simultaneous hV hd (B := g) ⟨p,hp,(hg p) ▸ hi⟩
    have hyi : f y i ≠ 0 := (hg y).symm ▸ hy2
    refine ⟨_,⟨_,⟨⟨y,hy,rfl⟩,hyi⟩,rfl⟩,?_⟩
    rw [PolynomialFrame.section_eval hG eG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hyi)) hy1
  · rintro _ ⟨_,⟨⟨x,hx,rfl⟩,_⟩,rfl⟩
    rw [PolynomialFrame.section_eval hF eF,PolynomialFrame.section_eval hG eG,
      PolynomialFrame.section_eval hH eH,pow_mul,mul_pow,hs x hx]
    ring
  · rw [PolynomialFrame.section_eval hH eH,pow_mul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (pow_ne_zero _ (inv_ne_zero hi))) hn

end Boundary.Normal
