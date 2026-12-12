import Projection.Uniqueness

/-!
# Sign change of forms, analytic extensions and residues

The operation descends to rational forms and is involutive.
Both sides of the residue identity change sign simultaneously.
-/

noncomputable section

namespace Boundary.Canonical

open Set Filter Topology Projective

variable {ι : Type} {d : ℕ}

def TopForm.opposite (a : TopForm ι d) : TopForm ι d :=
  {a with numerator := fun I => -a.numerator I}

@[simp] theorem TopForm.opposite_domain (a : TopForm ι d) :
    a.opposite.domain = a.domain := rfl

@[simp] theorem TopForm.opposite_opposite (a : TopForm ι d) :
    a.opposite.opposite = a := by simp [opposite]

theorem TopForm.opposite_coefficient (a : TopForm ι d) (x : CLine ι) (I : Fin d → ι) :
    a.opposite.coefficient x I = -a.coefficient x I := by
  simp [coefficient,opposite,neg_div]

variable [Fintype ι] {X Y : Set (CLine ι)} {S : Set (RLine ι)}

@[simp] theorem TopForm.opposite_pull (a : TopForm ι d)
    (g : Parameter ℂ d → CLine ι) (u : Parameter ℂ d) :
    a.opposite.pull g u = -a.pull g u := by
  simp only [pull,opposite_coefficient,neg_mul,Finset.sum_neg_distrib]
  rfl

def oppositeExpr (a : Expression d X) : Expression d X := ⟨a.val.opposite,a.property⟩

theorem TopForm.Same.opposite {a b : TopForm ι d} (h : a.Same b X) :
    a.opposite.Same b.opposite X := by
  obtain ⟨D,hd,hs,he⟩ := h
  exact ⟨D,hd,hs,fun c u hu hx => by rw [opposite_pull,opposite_pull,he c u hu hx]⟩

def opposite (ω : RationalForm d X) : RationalForm d X :=
  Quotient.map oppositeExpr (fun _ _ h => TopForm.Same.opposite h) ω

theorem opposite_form (a : Expression d X) : opposite (form a) = form (oppositeExpr a) := rfl

@[simp] theorem opposite_twice (ω : RationalForm d X) : opposite (opposite ω) = ω := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep ω
  change form (oppositeExpr (oppositeExpr a)) = form a
  exact congrArg form (Subtype.ext a.val.opposite_opposite)

theorem TopForm.NonzeroOn.opposite {a : TopForm ι d} (h : a.NonzeroOn X) :
    a.opposite.NonzeroOn X := by
  obtain ⟨c,u,hu,hm,hn⟩ := h
  exact ⟨c,u,hu,hm,by rw [opposite_pull];exact neg_ne_zero.mpr hn⟩

theorem RegularAt.opposite {a : TopForm ι d} {p : CLine ι} (h : RegularAt a X p) :
    RegularAt a.opposite X p := by
  intro c u hu hp
  obtain ⟨g,hg,he⟩ := h c u hu hp
  exact ⟨-g,hg.neg,he.mono fun v hv hx => by rw [Pi.neg_apply,TopForm.opposite_pull,hv hx]⟩

theorem NoOtherPoles.opposite {a : TopForm ι (d+1)} (h : NoOtherPoles a X S) :
    NoOtherPoles a.opposite X S := fun p hs hd => (h p hs hd).opposite

theorem SimpleAt.opposite {a : TopForm ι (d+1)} {b : TopForm ι d} {p : CLine ι}
    {c : Adapted d X Y p} (hs : SimpleAt a b c) : SimpleAt a.opposite b.opposite c := by
  obtain ⟨g,⟨ha,hg⟩,hn,he⟩ := hs
  refine ⟨-g,⟨ha.neg,hg.mono fun v hv hx => ?_⟩,neg_ne_zero.mpr hn,he.mono fun v hv => ?_⟩
  · rw [Pi.neg_apply,TopForm.opposite_pull,hv hx,mul_neg]
  · exact ⟨hv.1,by rw [Pi.neg_apply,TopForm.opposite_pull,hv.2]⟩

theorem Residue.opposite {a : TopForm ι (d+1)} {b : TopForm ι d}
    (h : Residue a b X Y) : Residue a.opposite b.opposite X Y := by
  obtain ⟨D,hd,hn,hs⟩ := h
  exact ⟨D,hd,hn,fun p hp => ⟨(hs p hp).1,fun c => ((hs p hp).2 c).opposite⟩⟩

end Boundary.Canonical
