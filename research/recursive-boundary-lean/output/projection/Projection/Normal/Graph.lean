import Projection.Normal.Transport
import Projection.Lift
import Boundary.RealEquations
import Boundary.ProjectiveModel

/-!
# Transport to the original Plücker coordinates

The inverse linear Plücker action recovers the pivot and every one-column
replacement minor even for the original, unnormalized external matrix.
The graph over the entire real locus generates the whole complex component.
-/

noncomputable section

namespace Boundary.Normal

open Set MvPolynomial Projective Boundary.Affine Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {B : Mat 8 8 ℝ}

def original (B : Mat 8 8 ℝ) (x : Coord) : Point Label := delta (graph x * B)

theorem original_complex (B : Mat 8 8 ℝ) (x : Coord) :
    cx (original B x) = delta (graph (cx x) * complexBasis B) := by
  have he : toComplex (graph x) = graph (cx x) := complex_graph (unflatten x)
  rw [← he,← complex_product]
  exact funext fun i => (delta_complex _ _).symm

theorem original_polynomial (B : Mat 8 8 ℝ) (I : Label) :
    ∃ p : MvPolynomial Idx ℝ, ∀ x, original B x I = eval x p := by
  refine ⟨delta (graph (X : Idx → MvPolynomial Idx ℝ) * B.map C) I,fun x => ?_⟩
  have he : (graph (X : Idx → MvPolynomial Idx ℝ)).map (eval x) = graph x := by
    ext i j
    fin_cases j <;> simp [graph, Matrix.one_apply, apply_ite (eval x)]
  have hb : (B.map C).map (eval x) = B := by ext i j; simp
  rw [delta,RingHom.map_det_submatrix,Matrix.map_mul,he,hb]
  rfl

theorem recover_minor (hB : B.det ≠ 0) (I : Label) :
    ∃ p : MvPolynomial Label ℝ, p.IsHomogeneous 1 ∧
      ∀ x, eval (original B x) p = delta (graph x) I := by
  let A := complexBasis B
  obtain ⟨p,q,hp,_,he⟩ := split_coefficients (homogeneous_action A⁻¹ I)
  refine ⟨p,hp,fun x => ?_⟩
  have hh : eval (Complex.ofRealHom ∘ original B x) (actionPolynomial A⁻¹ I) =
      Complex.ofReal (delta (graph x) I) := by
    change eval (cx (original B x)) _ = _
    rw [original_complex,eval_action,Matrix.mul_nonsing_inv_cancel_right _ _
      (isUnit_iff_ne_zero.mpr (complexBasis_det hB))]
    have hg : toComplex (graph x) = graph (cx x) := complex_graph (unflatten x)
    rw [← hg,delta_complex]
  rw [he,map_add,map_mul,eval_C,← MvPolynomial.map_eval,← MvPolynomial.map_eval] at hh
  simpa using congrArg Complex.re hh

theorem original_frame (hB : B.det ≠ 0) : PolynomialFrame (original B) := by
  refine ⟨original_polynomial B,?_,fun i => ?_⟩
  · obtain ⟨u,hu,he⟩ := recover_minor hB pcols
    exact ⟨u,hu,fun x => (he x).trans (delta_piv x)⟩
  · obtain ⟨p,hp,he⟩ := recover_minor hB (replacement i)
    exact ⟨p,hp,fun x => (he x).trans (delta_replacement x i)⟩

theorem original_full (hB : B.det ≠ 0) (x : Coord) :
    Full (graph (cx x) * complexBasis B) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((original_frame hB).nonzero x)
  exact ⟨i,by rw [← original_complex];exact Complex.ofReal_ne_zero.mpr hi⟩

variable {hB : B.det ≠ 0} {P : Variety Idx} {V : Cone} {n : ℕ} {T : Set Coord}

theorem original_generates (h : Restriction B hB n V P)
    (hP : P.asIdeal = equations T) :
    Generates (original B '' realLocus P) (model (move (complexBasis B) V.val)) := by
  have hne : (graph ⁻¹' V.val).Nonempty := by
    rw [h.complex,← compactify_chart]
    exact compactify_meets P
  intro d F hf
  constructor
  · rintro hv _ ⟨x,hx,rfl⟩
    have he : graph (cx x) ∈ V.val := by
      change cx x ∈ graph ⁻¹' V.val
      rw [h.complex]
      exact hx
    rw [original_complex]
    exact (framePoint_eval_zero hf _ (original_full hB x)).mp
      (hv _ (mem_model.mpr ⟨_,⟨_,he,rfl⟩,_,rfl⟩))
  · intro hs
    have ht : aeval graphPoly (pull (complexBasis B) F) ∈ P.asIdeal := by
      rw [hP,mem_equations]
      intro x hx
      rw [eval_graph_pullback,eval_pull,← original_complex]
      exact hs _ ⟨x,(subset_realLocus_iff.mpr hP.le) hx,rfl⟩
    have hv : Vanishes (move (complexBasis B) V.val) F := by
      rw [vanishes_move]
      apply V.property.2.vanishes_of_chart V.property.1 hne (homogeneous_pull hf _)
      rw [vanishes_on_graph,h.complex,vanishingIdeal_zeroLocus_eq_radical,Ideal.IsPrime.radical P.isPrime]
      exact ht
    intro y hy
    obtain ⟨A,hA,ha,rfl⟩ := mem_model.mp hy
    exact (framePoint_eval_zero hf A ha).mpr (hv _ hA)

end Boundary.Normal
