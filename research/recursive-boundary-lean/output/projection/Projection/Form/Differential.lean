import Projection.Form.Scalar
import Projection.AnalyticPull

/-!
# Agreement of the algebraic determinant and the analytic Jacobian

Work on the open domain of a rational expression, before passing to
equivalence classes. Both computations differentiate the same polynomial
identity, including the common denominator.
-/

noncomputable section

namespace Boundary.Canonical.FieldForm

open Set Filter Topology MvPolynomial

variable {d : ℕ} {S : Set (Space d)} {f : Space d → ℂ} {r : K d}

theorem poly_analytic (p : R d) (x : Space d) :
    AnalyticAt ℂ (fun y => eval y p) x :=
  AnalyticOnNhd.eval_mvPolynomial p x (mem_univ _)

theorem eval_partial (i : Fin d) (p : R d) (x : Space d) :
    fderiv ℂ (fun y => eval y p) x (Pi.single i 1) = eval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add (poly_analytic p x).differentiableAt
      (poly_analytic q x).differentiableAt,add_apply,hp,hq]
  | mul_X p j hp =>
    have hx : fderiv ℂ (fun y : Space d => eval y (X j)) x =
        (ContinuousLinearMap.proj j : Space d →L[ℂ] ℂ) := by
      simp only [eval_X]
      exact (ContinuousLinearMap.proj j : Space d →L[ℂ] ℂ).hasFDerivAt.fderiv
    simp only [pderiv_mul,map_add,map_mul]
    rw [fderiv_fun_mul (poly_analytic p x).differentiableAt
      (poly_analytic (X j) x).differentiableAt,add_apply,
      smul_apply,smul_apply,hp,hx]
    simp only [smul_eq_mul,ContinuousLinearMap.proj_apply,pderiv_X,Pi.single_apply]
    split <;> simp <;> ring

def substitute {ι : Type} (z : ι → K d) : MvPolynomial ι ℂ →+* K d :=
  eval₂Hom ((embed d).comp C) z

namespace Rep

theorem polynomial {ι : Type} {g : Space d → ι → ℂ} {z : ι → K d}
    (h : ∀ i, Rep S (fun x => g x i) (z i)) (p : MvPolynomial ι ℂ) :
    Rep S (fun x => eval (g x) p) (substitute z p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C,substitute,eval₂Hom_C,RingHom.comp_apply]
    exact const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,substitute,eval₂Hom_X']
    exact hp.mul (h i)

theorem analytic (hf : Rep S f r) (ho : IsOpen S) {x : Space d} (hx : x ∈ S) :
    AnalyticAt ℂ f x := by
  obtain ⟨p,q,_,he⟩ := hf
  apply ((poly_analytic p x).div (poly_analytic q x) (he x hx).1).congr
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (div_eq_iff (he y hy).1).mpr (he y hy).2

theorem differentiate (hf : Rep S f r) (ho : IsOpen S) (i : Fin d) :
    Rep S (fun x => fderiv ℂ f x (Pi.single i 1)) (derive i r) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨0,0,by rw [map_zero,mul_zero],by simp⟩
  obtain ⟨p,q,he,hh⟩ := id hf
  have hq := embed_ne (p := q) (by intro e;exact (hh x hx).1 (by rw [e,map_zero]))
  have hd := congrArg (derive i) he
  rw [derive_embed,Derivation.leibniz,derive_embed,smul_eq_mul,smul_eq_mul] at hd
  have hv : derive i r = (embed d (pderiv i p) - r * embed d (pderiv i q)) / embed d q := by
    rw [eq_div_iff hq,hd]; ring
  rw [hv]
  apply (((poly (pderiv i p)).sub (hf.mul (poly (pderiv i q)))).div
    (poly q) (fun y hy => (hh y hy).1)).congr
  intro y hy
  have heq : (fun z => eval z p) =ᶠ[𝓝 y] (fun z => f z * eval z q) :=
    Eventually.mono (ho.mem_nhds hy) fun z hz => (hh z hz).2
  have h := DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℂ)) (Pi.single i 1)
  rw [eval_partial,fderiv_fun_mul (hf.analytic ho hy).differentiableAt
    (poly_analytic q y).differentiableAt,add_apply,
    smul_apply,smul_apply,eval_partial,
    smul_eq_mul,smul_eq_mul] at h
  dsimp only
  rw [div_eq_iff (hh y hy).1,h]; ring

theorem det {A : Space d → Matrix (Fin d) (Fin d) ℂ} {B : Matrix (Fin d) (Fin d) (K d)}
    (h : ∀ i j, Rep S (fun x => A x i j) (B i j)) :
    Rep S (fun x => (A x).det) B.det := by
  simp only [Matrix.det_apply']
  refine sum _ fun σ _ => Rep.mul ?_ (prod _ fun i _ => h (σ i) i)
  simpa only [map_intCast] using (const (S := S) ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ))

theorem jacobian {g : Space d → Space d} {z : Fin d → K d}
    (h : ∀ i, Rep S (fun x => g x i) (z i)) (ho : IsOpen S) :
    Rep S (fun x => (fderiv ℂ g x).det) (Matrix.of fun i j => derive j (z i)).det := by
  simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix']
  refine det fun i j => ((h i).differentiate ho j).congr ?_
  intro x hx
  have hd : DifferentiableAt ℂ g x :=
    (analyticAt_pi_iff.mpr fun t => (h t).analytic ho hx).differentiableAt
  dsimp only
  rw [fderiv_apply hd i]
  rfl

end Rep

end Boundary.Canonical.FieldForm
