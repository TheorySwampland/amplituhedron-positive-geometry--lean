import Projection.Form.Field
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Evaluating rational functions on a common domain

The field element and its ordinary scalar function are related by a
single polynomial fraction with denominator nonzero at every tested point.
-/

noncomputable section

namespace Boundary.Canonical.FieldForm

open Set Filter Topology MvPolynomial

abbrev Space (d : ℕ) := Fin d → ℂ

variable {d : ℕ} {S T : Set (Space d)} {f g : Space d → ℂ} {r s : K d}

def Rep (S : Set (Space d)) (f : Space d → ℂ) (r : K d) : Prop :=
  ∃ p q : R d, embed d p = r * embed d q ∧
    ∀ x ∈ S, eval x q ≠ 0 ∧ eval x p = f x * eval x q

namespace Rep

theorem mono (hf : Rep S f r) (h : T ⊆ S) : Rep T f r := by
  obtain ⟨p,q,he,hh⟩ := hf
  exact ⟨p,q,he,fun x hx => hh x (h hx)⟩

theorem congr (hf : Rep S f r) (h : EqOn f g S) : Rep S g r := by
  obtain ⟨p,q,he,hh⟩ := hf
  exact ⟨p,q,he,fun x hx => by rw [← h hx]; exact hh x hx⟩

theorem poly (p : R d) : Rep S (fun x => eval x p) (embed d p) :=
  ⟨p,1,by rw [map_one,mul_one],fun x _ => by simp⟩

theorem const (c : ℂ) : Rep S (fun _ => c) (embed d (C c)) :=
  (poly (C c)).congr (fun _ _ => eval_C _)

theorem zero : Rep S (fun _ => 0) 0 := by simpa using (const (S := S) 0)

theorem one : Rep S (fun _ => 1) 1 := by simpa using (const (S := S) 1)

theorem add (hf : Rep S f r) (hg : Rep S g s) :
    Rep S (fun x => f x + g x) (r+s) := by
  obtain ⟨a,b,he,hh⟩ := hf
  obtain ⟨p,q,hp,ht⟩ := hg
  refine ⟨a*q + p*b,b*q,?_,fun x hx => ?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,he,hp];ring
  · obtain ⟨hb,ha⟩ := hh x hx
    obtain ⟨hq,hp⟩ := ht x hx
    rw [map_add,map_mul,map_mul,map_mul,ha,hp]
    exact ⟨mul_ne_zero hb hq,by ring⟩

theorem neg (hf : Rep S f r) : Rep S (fun x => -f x) (-r) := by
  obtain ⟨p,q,he,hh⟩ := hf
  refine ⟨-p,q,by rw [map_neg,he,neg_mul],fun x hx => ⟨(hh x hx).1,?_⟩⟩
  rw [map_neg,(hh x hx).2,neg_mul]

theorem sub (hf : Rep S f r) (hg : Rep S g s) :
    Rep S (fun x => f x - g x) (r-s) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Rep S f r) (hg : Rep S g s) :
    Rep S (fun x => f x * g x) (r*s) := by
  obtain ⟨a,b,he,hh⟩ := hf
  obtain ⟨p,q,hp,ht⟩ := hg
  refine ⟨a*p,b*q,?_,fun x hx => ?_⟩
  · rw [map_mul,map_mul,he,hp];ring
  · obtain ⟨hb,ha⟩ := hh x hx
    obtain ⟨hq,hp⟩ := ht x hx
    rw [map_mul,map_mul,ha,hp]
    exact ⟨mul_ne_zero hb hq,by ring⟩

theorem nonzero (hf : Rep S f r) {x : Space d} (hx : x ∈ S) (hn : f x ≠ 0) : r ≠ 0 := by
  obtain ⟨p,q,he,ht⟩ := hf
  intro hr
  rw [hr,zero_mul] at he
  have h0 := embed_injective (he.trans (map_zero _).symm)
  have h := (ht x hx).2
  rw [h0,map_zero] at h
  exact mul_ne_zero hn (ht x hx).1 h.symm

theorem inv (hf : Rep S f r) (hn : ∀ x ∈ S, f x ≠ 0) :
    Rep S (fun x => (f x)⁻¹) r⁻¹ := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨0,0,by rw [map_zero,mul_zero],by simp⟩
  have hr := hf.nonzero hx (hn x hx)
  obtain ⟨p,q,he,ht⟩ := hf
  refine ⟨q,p,by rw [he,inv_mul_cancel_left₀ hr],fun y hy => ?_⟩
  rw [(ht y hy).2,inv_mul_cancel_left₀ (hn y hy)]
  exact ⟨mul_ne_zero (hn y hy) (ht y hy).1,rfl⟩

theorem div (hf : Rep S f r) (hg : Rep S g s) (hn : ∀ x ∈ S, g x ≠ 0) :
    Rep S (fun x => f x / g x) (r/s) := by simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem sum {ι : Type} (s : Finset ι) {f : ι → Space d → ℂ} {r : ι → K d}
    (h : ∀ i ∈ s, Rep S (f i) (r i)) :
    Rep S (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (S := S))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type} (s : Finset ι) {f : ι → Space d → ℂ} {r : ι → K d}
    (h : ∀ i ∈ s, Rep S (f i) (r i)) :
    Rep S (fun x => ∏ i ∈ s, f i x) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (S := S))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem same_value (hf : Rep S f r) (hg : Rep T g r) {x : Space d} (hx : x ∈ S) (hy : x ∈ T) :
    f x = g x := by
  obtain ⟨a,b,he,hh⟩ := hf
  obtain ⟨p,q,hp,ht⟩ := hg
  have h : a*q = p*b := embed_injective (by rw [map_mul,map_mul,he,hp]; ring)
  have hv := congrArg (eval x) h
  obtain ⟨hb,ha⟩ := hh x hx
  obtain ⟨hq,hq'⟩ := ht x hy
  rw [map_mul,map_mul,ha,hq'] at hv
  apply mul_right_cancel₀ (mul_ne_zero hb hq)
  simpa only [mul_assoc,mul_comm (eval x q) (eval x b)] using hv

theorem unique (hf : Rep S f r) (hg : Rep S g s) (ho : IsOpen S) (hn : S.Nonempty)
    (he : EqOn f g S) : r = s := by
  obtain ⟨a,b,ha,hb⟩ := hf
  obtain ⟨p,q,hp,hq⟩ := hg
  obtain ⟨x,hx⟩ := hn
  have heq : a*q = p*b := by
    apply MvPolynomial.funext
    have h : (fun z => eval z (a*q)) = (fun z => eval z (p*b)) := by
      apply (AnalyticOnNhd.eval_mvPolynomial (a*q)).eq_of_eventuallyEq
        (AnalyticOnNhd.eval_mvPolynomial (p*b)) (z₀ := x)
      filter_upwards [ho.mem_nhds hx] with y hy
      rw [map_mul,map_mul,(hb y hy).2,(hq y hy).2,he hy]
      ring
    exact congrFun h
  have hv := congrArg (embed d) heq
  have h₁ := embed_ne (p := b) (by intro e;exact (hb x hx).1 (by rw [e,map_zero]))
  have h₂ := embed_ne (p := q) (by intro e;exact (hq x hx).1 (by rw [e,map_zero]))
  rw [map_mul,map_mul,ha,hp] at hv
  apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
  simpa only [mul_assoc,mul_comm (embed d q) (embed d b)] using hv

end Rep

end Boundary.Canonical.FieldForm
