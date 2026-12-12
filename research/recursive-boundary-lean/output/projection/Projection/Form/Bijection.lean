import Projection.Form.Symbol
import Projection.Opposite

/-!
# All rational top differentials, with equality and sign

For every choice of graph chart on the complex Grassmannian, the
analytic equivalence classes correspond bijectively to the top exterior
power of the Kähler differentials of the chart's fraction field.
-/

noncomputable section

namespace Boundary.Canonical.FieldForm

open Projective Projectivization MvPolynomial Set Topology Filter

attribute [local irreducible] Matrix.det Matrix.inv

abbrev Valid (k : ℕ) := Canonical.Expression (4*k) (grass k)
abbrev Classes (k : ℕ) := RationalForm (4*k) (grass k)

variable {k : ℕ} (e : Positions k) (p q : R (4*k))

def fraction : Expression k where
  pivot := Chart.pivot e
  numerator I := if I = ordered e then rename (ordered e) p else 0
  denominator := rename (ordered e) q

theorem fraction_domain (u : Space (4*k)) :
    graph e u ∈ (fraction e p q).domain ↔ eval u q ≠ 0 := by
  simp only [TopForm.domain,mem_ofPred_eq,fraction,eval_rename,read_graph]
  exact and_iff_right (Chart.param_mem _ _)

theorem fraction_valid (hk : 1 ≤ k) (hq : q ≠ 0) : (fraction e p q).RationalOn (grass k) := by
  rw [rational_iff hk]
  by_contra h
  apply hq
  apply MvPolynomial.funext
  intro u
  rw [map_zero]
  by_contra hu
  exact h ⟨_,graph_member e u,(fraction_domain e p q u).mpr hu⟩

theorem fraction_pull (u : Space (4*k)) :
    (fraction e p q).pull (graph e) u = eval u p / eval u q := by
  rw [TopForm.pull,Finset.sum_eq_single (ordered e)]
  · have he : (fraction e p q).selected (graph e) (ordered e) = id := funext (read_graph e)
    rw [he,fderiv_id]
    simp [TopForm.coefficient,fraction,eval_rename,read_graph,ContinuousLinearMap.det]
  · intro I _ hi
    simp [TopForm.coefficient,fraction,hi]
  · simp

theorem fraction_coefficient (hk : 1 ≤ k) (hq : q ≠ 0) :
    coefficient _ (symbol e (fraction e p q)) = embed _ p / embed _ q := by
  have hd := (fraction_valid e p q hk hq).1
  refine ((pull_rep e (fraction e p q)).mono
    (T := graph e ⁻¹' (grass k ∩ (fraction e p q).domain)) (fun _ hu => hu.2)).unique
    ((Rep.poly p).div (Rep.poly q) (fun u hu => (fraction_domain e p q u).mp hu.2))
    (graph_open e hd) (graph_nonempty e hd) ?_
  exact fun u _ => fraction_pull e p q u

def interpret : Classes k → Top (4*k) :=
  Quotient.lift (fun a : Valid k => symbol e a.val) (fun _ _ h => symbol_eq e h)

theorem interpret_form (a : Valid k) : interpret e (form a) = symbol e a.val := rfl

theorem interpret_injective (hk : 1 ≤ k) : Function.Injective (interpret e) := by
  intro f g h
  obtain ⟨a,rfl⟩ := Quotient.exists_rep f
  obtain ⟨b,rfl⟩ := Quotient.exists_rep g
  exact (form_eq_iff a b).mpr ((same_iff e hk a.property b.property).mpr h)

theorem interpret_surjective (hk : 1 ≤ k) : Function.Surjective (interpret e) := by
  intro w
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (R (4*k)) (coefficient _ w)
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hq
  let a : Valid k := ⟨fraction e p q,fraction_valid e p q hk hn⟩
  exact ⟨form a,coefficient_injective ((fraction_coefficient e p q hk hn).trans h)⟩

def comparison (hk : 1 ≤ k) : Classes k ≃ Top (4*k) :=
  Equiv.ofBijective (interpret e) ⟨interpret_injective e hk,interpret_surjective e hk⟩

theorem compare_form (hk : 1 ≤ k) (a : Valid k) :
    comparison e hk (form a) = symbol e a.val := rfl

theorem compare_nonzero (hk : 1 ≤ k) (a : Valid k) :
    a.val.NonzeroOn (grass k) ↔ comparison e hk (form a) ≠ 0 :=
  nonzero_iff e hk a.property

theorem compare_opposite (hk : 1 ≤ k) (w : Classes k) :
    comparison e hk (opposite w) = -comparison e hk w := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep w
  change symbol e a.val.opposite = -symbol e a.val
  apply coefficient_injective
  rw [map_neg]
  have hd := a.property.1
  refine ((pull_rep e a.val.opposite).mono
    (T := graph e ⁻¹' (grass k ∩ a.val.domain)) (fun _ hu => hu.2)).unique
    ((pull_rep e a.val).neg.mono (fun _ hu => hu.2)) (graph_open e hd) (graph_nonempty e hd) ?_
  exact fun u _ => TopForm.opposite_pull _ _ u

theorem canonical_nonzero (hk : 1 ≤ k) {S : Set (RLine (Labels k))} {normal : Bool}
    {o : Oriented (4*k) (inside (grass k) S)} {w : Classes k}
    (h : IsCanonical normal (4*k) (grass k) S o w) : comparison e hk w ≠ 0 := by
  obtain ⟨a,rfl,ha⟩ := h.nonzero
  exact (compare_nonzero e hk a).mp ha

end Boundary.Canonical.FieldForm
