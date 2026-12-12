import Boundary.Restriction

/-!
# Ordered maximal minors in the projective semialgebraic condition

Retain just the usual increasing labels. The pullback to all alternating
minor coordinates is given by renaming variables. The nonzero representative
test is preserved because the row space is a four-plane.
-/

noncomputable section

namespace Boundary.Affine

open MvPolynomial

theorem HomogeneousUnion.select {ι κ : Type} {T : Set (Point ι)}
    (h : HomogeneousUnion T) (s : ι → κ) : HomogeneousUnion {x : Point κ | x ∘ s ∈ T} := by
  classical
  obtain ⟨L,hl,ht⟩ := h
  let transform := fun a : Finset (MvPolynomial ι ℝ) × Finset (MvPolynomial ι ℝ) =>
    (a.1.image (rename s), a.2.image (rename s))
  refine ⟨L.image transform,?_,?_⟩
  · intro a ha p hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨d,hd⟩ := hl b hb q (Finset.mem_union_left _ hq)
      exact ⟨d,hd.rename_isHomogeneous⟩
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨d,hd⟩ := hl b hb q (Finset.mem_union_right _ hq)
      exact ⟨d,hd.rename_isHomogeneous⟩
  · intro x
    rw [Set.mem_setOf_eq,ht,Finset.exists_mem_image]
    simp only [transform,Finset.forall_mem_image,eval_rename]

end Boundary.Affine

namespace Boundary.Pivot.Plucker

open Boundary.Affine

attribute [local irreducible] Matrix.det

abbrev Ordered := {s : Label // StrictMono s}
def orderedMinors (A : Frame) : Ordered → ℝ := fun s => delta A s.val

theorem ordered_nonzero (A : Frame) (p : Plane) (ha : rowSpace A = p.space) :
    orderedMinors A ≠ 0 := by
  have hr := p.dimension
  rw [← ha,rowSpace,Matrix.finrank_span_range_row] at hr
  obtain ⟨s,hs,hne⟩ := (rank_iff_ordered_minor A).mp hr
  exact fun h => hne (congrFun h ⟨s,hs⟩)

def OrderedSigns (S : Set Plane) : Prop :=
  ∃ T : Set (Ordered → ℝ), HomogeneousUnion T ∧
    ∀ (A : Frame) (p : Plane), rowSpace A = p.space →
      (p ∈ S ↔ ∃ c : ℝ, c ≠ 0 ∧ c • orderedMinors A ≠ 0 ∧ c • orderedMinors A ∈ T)

theorem OrderedSigns.projective {S : Set Plane} (h : OrderedSigns S) : ProjectiveSigns S := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨_,hT.select (Subtype.val : Ordered → Label),?_⟩
  intro A p hp
  rw [h A p hp]
  constructor
  · rintro ⟨c,hc,hn,ht⟩
    refine ⟨c,hc,?_,ht⟩
    intro he
    apply hn
    funext i
    exact congrFun he i.val
  · rintro ⟨c,hc,-,ht⟩
    exact ⟨c,hc,smul_ne_zero hc (ordered_nonzero A p hp),ht⟩

end Boundary.Pivot.Plucker
