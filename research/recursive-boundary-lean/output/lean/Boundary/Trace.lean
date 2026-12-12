import Boundary.FourStep

/-!
# The real traces before checking the component criterion

The definitions of all four sets remain unchanged. Their containment in
the closure of the original image suffices for the one-sided exclusions.
No closedness assumption on that image and no semialgebraicity assumption
on any parent is used here.
-/

noncomputable section

namespace Boundary
open Set Filter Topology Boundary.Affine

namespace Orthant

variable {ι : Type} {W : Window ι} {K J : Finset ι} {S T : Set (Point ι)}
  {P : Variety ι}

theorem with_closure (h : Orthant W K S) : Orthant W K (closure S) := by
  refine ⟨h.corner, ?_⟩
  intro u hu huK
  filter_upwards [W.isOpen_zone.mem_nhds hu, (h.model u hu huK).eventually_nhds]
    with v hv hm
  refine ⟨fun hc i hi => ?_, fun hvK => subset_closure (hm.self_of_nhds.mpr hvK)⟩
  by_contra! hneg
  have htar := W.e.map_source (W.subset hv)
  have ht : Tendsto W.e.symm (𝓝 (W.e v)) (𝓝 v) := by
    simpa only [W.e.left_inv (W.subset hv)] using (W.e.continuousAt_symm htar).tendsto
  have hn : ∀ᶠ w in 𝓝 v, w i < 0 :=
    (continuous_apply i).continuousAt.eventually (gt_mem_nhds hneg)
  obtain ⟨y, hy, hyt, hmy, hny⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    ((W.e.open_target.eventually_mem htar).and (ht.eventually (hm.and hn)))).exists
  rw [W.e.right_inv hyt] at hmy
  exact hny.not_ge (hmy.mp hy i hi)

theorem start_in_closure (h : Orthant W K S) :
    Follows W K (closure S) ∅ (ambient ι) S :=
  ⟨h.initial.included, h.initial.ambient, subset_closure, h.initial.contains⟩

theorem trace_next [DecidableEq ι] (h : Orthant W K S)
    (step : Follows W K (closure S) J P T) {i : ι} (hi : i ∈ K) (hn : i ∉ J) :
    Follows W K (closure S) (insert i J) (W.face (insert i J))
      (induced P T (W.face (insert i J))) :=
  h.with_closure.advance_of_closure_subset step hi hn (closure_minimal step.subset isClosed_closure)

end Orthant

namespace FourStep

variable {W : Window Idx} {S : Set Coord}

structure Traces (W : Window Idx) (S : Set Coord) : Prop where
  one : Follows W walls (closure S) first (W.face first) (S₁ W S)
  two : Follows W walls (closure S) second (W.face second) (S₂ W S)
  three : Follows W walls (closure S) third (W.face third) (S₃ W S)
  four : Follows W walls (closure S) walls (W.face walls) (S₄ W S)

theorem real_traces (h : Orthant W walls S) : Traces W S := by
  have h₁ : Follows W walls (closure S) first (W.face first) (S₁ W S) :=
    h.trace_next h.start_in_closure (i := (0,3)) (by decide) (by decide)
  have h₂ : Follows W walls (closure S) second (W.face second) (S₂ W S) :=
    h.trace_next h₁ (i := (1,2)) (by decide) (by decide)
  have h₃ : Follows W walls (closure S) third (W.face third) (S₃ W S) :=
    h.trace_next h₂ (i := (2,3)) (by decide) (by decide)
  exact ⟨h₁, h₂, h₃, h.trace_next h₃ (i := (3,2)) (by decide) (by decide)⟩

end FourStep
end Boundary
