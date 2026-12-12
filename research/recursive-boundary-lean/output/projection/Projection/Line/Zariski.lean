import Projection.Line.Coordinate
import Mathlib.Algebra.Polynomial.Roots

/-!
# The Zariski topology on the ordinary projective line

At a point outside a proper closed set, choose a principal open and an
affine coordinate. Its defining polynomial restricts to a nonzero
univariate polynomial. Only one point is missed by that coordinate.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Projective Projectivization MvPolynomial

local instance : TopologicalSpace (P ℂ) := zariski (Fin 2)

theorem closed_singleton (x : P ℂ) : IsClosed {x} := by
  obtain ⟨i,hi⟩ := exists_mem_affineOpen x
  apply isOpen_compl_iff.mp
  intro p hp
  have he (y : P ℂ) : y = x ↔ ∀ j, eval y.rep (pointEquation x.rep i j) = 0 := by
    have h := pointEquation_iff x.rep_ne_zero (show x.rep i ≠ 0 from hi) y.rep_ne_zero
    rwa [mk_rep,mk_rep] at h
  have hn : ¬ ∀ j, eval p.rep (pointEquation x.rep i j) = 0 := fun h => hp ((he p).mpr h)
  obtain ⟨j,hj⟩ := not_forall.mp hn
  exact ⟨_,_,pointEquation_homogeneous _ _ _,hj,fun q hq hx => hq ((he q).mp hx j)⟩

theorem zariski_t1 : T1Space (P ℂ) := ⟨closed_singleton⟩

def poly (i : Fin 2) (F : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval (fun j => if j = i then (1 : Polynomial ℂ) else Polynomial.X) F

theorem eval_poly (i : Fin 2) (F : MvPolynomial (Fin 2) ℂ) (x : P ℂ)
    (hi : x ∈ affineOpen i) :
    (poly i F).eval (coord i x) = eval (affine i x) F := by
  have he (j : Fin 2) :
      Polynomial.eval (coord i x) (if j = i then (1 : Polynomial ℂ) else Polynomial.X) =
      affine i x j := by
    rcases either i j with h|h <;> subst j
    · simp [affine_self hi]
    · simp [coord]
  induction F using MvPolynomial.induction_on with
  | C a => simp [poly,Polynomial.algebraMap_eq]
  | add f g hf hg => simp only [poly,map_add,Polynomial.eval_add] at *;rw [hf,hg]
  | mul_X f j hf =>
    simp only [poly,map_mul,Polynomial.eval_mul,aeval_X,eval_X] at *
    rw [hf,he]

theorem eval_poly_zero (i : Fin 2) {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hf : F.IsHomogeneous d) (x : P ℂ) (hi : x ∈ affineOpen i) :
    (poly i F).eval (coord i x) = 0 ↔ eval x.rep F = 0 := by
  have he : affine i x = (x.rep i)⁻¹ • x.rep := by
    funext j
    rw [affine,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have hn : x.rep i ≠ 0 := hi
  rw [eval_poly i F x hi,he,hf.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero hn))]

theorem proper_finite {S : Set (P ℂ)} (hs : IsClosed S) (hn : S ≠ univ) : S.Finite := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt eq_univ_of_forall hn)
  obtain ⟨d,F,hf,hne,hm⟩ := hs.isOpen_compl x hx
  obtain ⟨i,hi⟩ := exists_mem_affineOpen x
  have h : poly i F ≠ 0 := by
    intro he
    exact hne ((eval_poly_zero i hf x hi).mp (by rw [he,Polynomial.eval_zero]))
  let A := {z | (poly i F).IsRoot z}
  have ha : A.Finite := Polynomial.finite_setOfPred_isRoot h
  refine ((ha.image (fun z => param i (vec z))).insert (axis ℂ (other i))).subset ?_
  intro y hy
  by_cases he : y = axis ℂ (other i)
  · exact Or.inl he
  have hyi : y ∈ affineOpen i := by
    simpa only [other_other] using (away (i := other i)).mpr he
  exact Or.inr ⟨coord i y,(eval_poly_zero i hf y hyi).mpr
    (Classical.byContradiction fun hh => hm hh hy),param_coord hyi⟩

theorem line_infinite : (univ : Set (P ℂ)).Infinite := by
  have he : Function.Injective (fun z : ℂ => param 0 (vec z)) :=
    Function.LeftInverse.injective (g := coord 0) (fun z => coord_param _ _)
  exact (infinite_range_of_injective he).mono (subset_univ _)

theorem irreducible_line : IsIrreducible (univ : Set (P ℂ)) := by
  refine ⟨⟨axis ℂ 0,mem_univ _⟩,?_⟩
  intro U V hu hv hU hV
  obtain ⟨x,_,hx⟩ := hU
  obtain ⟨y,_,hy⟩ := hV
  have ha := proper_finite hu.isClosed_compl (fun he => (show x ∈ Uᶜ from he.symm ▸ mem_univ x) hx)
  have hb := proper_finite hv.isClosed_compl (fun he => (show y ∈ Vᶜ from he.symm ▸ mem_univ y) hy)
  obtain ⟨p,hp⟩ := (line_infinite.sdiff (ha.union hb)).nonempty
  exact ⟨p,hp.1,by_contradiction fun h => hp.2 (Or.inl h),by_contradiction fun h => hp.2 (Or.inr h)⟩

theorem dense_open_line {D : Set (P ℂ)} (hd : IsOpen D) (hn : D.Nonempty) : DenseOpen univ D := by
  have h := (isPreirreducible_iff_subset_closure_inter_open _).mp irreducible_line.2 D hd
    (by rwa [univ_inter])
  rw [univ_inter] at h
  exact ⟨⟨D,hd,(univ_inter _).symm⟩,univ_subset_iff.mp h⟩

theorem dimension_space : topologicalKrullDim (P ℂ) = 1 := by
  let _ := zariski_t1
  refine le_antisymm (Order.krullDim_le_one_iff.mpr fun Z => ?_)
    (Order.one_le_krullDim_iff.mpr ?_)
  · by_cases he : Z.carrier = univ
    · exact Or.inr fun _ _ => (subset_univ _).trans he.ge
    · have hs := (proper_finite Z.isClosed' he).isDiscrete.subsingleton_of_isPreirreducible
        Z.isIrreducible'.2
      left
      intro W hW
      obtain ⟨x,hx⟩ := W.isIrreducible'.1
      exact fun y hy => hs (hW hx) hy ▸ hx
  · let A : TopologicalSpace.IrreducibleCloseds (P ℂ) :=
      ⟨{axis ℂ 0},isIrreducible_singleton,closed_singleton _⟩
    let B : TopologicalSpace.IrreducibleCloseds (P ℂ) := ⟨univ,irreducible_line,isClosed_univ⟩
    exact ⟨A,B,lt_of_le_not_ge (subset_univ A.carrier) (fun h =>
      (axis_ne (K := ℂ) 0) (h (mem_univ (axis ℂ (other 0)))))⟩

theorem dimension_line : topologicalKrullDim (univ : Set (P ℂ)) = 1 :=
  (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ (P ℂ)).isHomeomorph).trans dimension_space

end Boundary.Canonical.Line
