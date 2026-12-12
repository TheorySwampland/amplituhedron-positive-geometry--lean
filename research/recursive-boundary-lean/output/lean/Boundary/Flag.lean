import Mathlib.RingTheory.KrullDimension.Field
import Boundary.Continuation
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# The complex closures of coordinate faces

Each new coordinate kills a rational function nonzero on the preceding slice.
The unused coordinates then extend the chain to a flag ending at a point.
This gives the required lower bounds on complex Krull dimensions without
assuming that a complete intersection has just one component.
-/

noncomputable section

open Filter Set Topology MvPolynomial

namespace Boundary

open Affine

/-- A rational chart together with the open domain of strict row parameters.
Signs of the opening coordinates are *not* restricted in the domain. -/
structure Window (ι : Type) where
  chart : Bichart ι
  zone : Set (Point ι)
  isOpen_zone : IsOpen zone
  subset : zone ⊆ chart.source
  base : Point ι
  at_base : base ∈ zone

namespace Window

variable {ι : Type} (W : Window ι)

abbrev e := W.chart.toOpenPartialHomeomorph

def patch (J : Finset ι) := W.e '' (W.zone ∩ slice W.base J)

/-- The complex irreducible variety selected by the indicated real patch. -/
def face (J : Finset ι) : Variety ι :=
  ⟨equations (W.patch J), prime_equations_image_slice J W.isOpen_zone W.at_base
    (fun i => (W.chart.forward_rat i).mono W.subset)⟩

theorem face_equations (J : Finset ι) : (W.face J).asIdeal = equations (W.patch J) := rfl

theorem face_eq_of_patch {J : Finset ι} {V : Set (Point ι)} (ho : IsOpen V)
    (hs : V ⊆ W.zone) (hn : (V ∩ slice W.base J).Nonempty) :
    (W.face J).asIdeal = equations (W.e '' (V ∩ slice W.base J)) :=
  (equations_image_slice (f := W.e) (fun i => (W.chart.forward_rat i).mono W.subset)
    ho hs hn).symm

theorem face_mem {J : Finset ι} {u : Point ι} (hu : u ∈ W.zone)
    (hs : u ∈ slice W.base J) : W.e u ∈ realLocus (W.face J) :=
  (subset_realLocus_iff (P := W.face J) (S := W.patch J) |>.mpr (W.face_equations J).le) ⟨u, ⟨hu, hs⟩, rfl⟩

theorem face_mem_of_source {J : Finset ι} {u : Point ι} (hu : u ∈ W.e.source)
    (hs : u ∈ slice W.base J) : W.e u ∈ realLocus (W.face J) := by
  have eq : (W.face J).asIdeal = equations (W.e '' (W.e.source ∩ slice W.base J)) :=
    equations_image_slice (f := W.e) W.chart.forward_rat W.isOpen_zone W.subset
      ⟨W.base, W.at_base, fun _ _ => rfl⟩
  exact (subset_realLocus_iff.mpr eq.le) ⟨u, ⟨hu, hs⟩, rfl⟩

/-- In the target chart there are no extra real branches of the selected
closure: the inverse coordinates are regular and the frozen ones are constant. -/
theorem face_inv {J : Finset ι} {y : Point ι} (hy : y ∈ W.e.target)
    (h : y ∈ realLocus (W.face J)) : W.e.symm y ∈ slice W.base J := by
  intro i hi
  have hr : RatOn W.e.target (fun z => W.e.symm z i - W.base i) :=
    (W.chart.inverse_rat i).sub (.const _)
  apply sub_eq_zero.mp
  refine hr.eq_zero_of_mem_realLocus ?_ (W.face_equations J) ?_ h hy
  · rintro _ ⟨u, ⟨hu, _⟩, rfl⟩
    exact W.e.map_source (W.subset hu)
  · rintro _ ⟨u, ⟨hu, huJ⟩, rfl⟩
    change W.e.symm (W.e u) i - W.base i = 0
    rw [W.e.left_inv (W.subset hu), huJ i hi, sub_self]

theorem face_mono {J K : Finset ι} (h : J ⊆ K) : W.face J ≤ W.face K := by
  change equations (W.patch J) ≤ equations (W.patch K)
  apply vanishingIdeal_anti_mono
  apply image_mono
  apply image_mono
  exact fun _ hx => ⟨hx.1, fun i hi => hx.2 i (h hi)⟩

theorem face_lt_insert [DecidableEq ι] {J : Finset ι} {i : ι} (hi : i ∉ J) :
    W.face J < W.face (insert i J) := by
  refine lt_of_le_of_ne (W.face_mono (Finset.subset_insert _ _)) ?_
  intro he
  have hc : Continuous (Function.update W.base i) := continuous_const.update i continuous_id
  have ht : Tendsto (Function.update W.base i) (𝓝[>] (W.base i)) (𝓝 W.base) := by
    simpa using hc.continuousWithinAt (x := W.base i) (s := Ioi (W.base i)) |>.tendsto
  obtain ⟨r, hr, hrb⟩ := ((ht.eventually (W.isOpen_zone.mem_nhds W.at_base)).and
    self_mem_nhdsWithin).exists
  have hslice : Function.update W.base i r ∈ slice W.base J := by
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  have hv := W.face_mem hr hslice
  rw [he] at hv
  have heq := W.face_inv (W.e.map_source (W.subset hr)) hv i (Finset.mem_insert_self _ _)
  rw [W.e.left_inv (W.subset hr), Function.update_self] at heq
  exact (ne_of_gt hrb) heq

/-- Lower dimension bound from a complete flag of strictly increasing prime
ideals. Codimension in a recursive step will follow by also bounding from above. -/
theorem dim_lower [Fintype ι] (J : Finset ι) :
    ((Fintype.card ι - J.card : ℕ) : ℕ∞) ≤ dim (W.face J) := by
  classical
  generalize hd : Fintype.card ι - J.card = d
  induction d generalizing J with
  | zero => simpa using (bot_le : (⊥ : ℕ∞) ≤ dim (W.face J))
  | succ d ih =>
    have hlt : J.card < (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hd' : Fintype.card ι - (insert i J).card = d := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih (insert i J) hd') 1).trans
      (Order.coheight_add_one_le (W.face_lt_insert hi))

/-- A chain of primes in the chart has length bounded by the number of
independent coordinates of the full affine space. -/
theorem dim_le_card [Fintype ι] (P : Variety ι) : dim P ≤ Fintype.card ι := by
  apply WithBot.coe_le_coe.mp
  have h : ((dim P : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial ι ℂ) :=
    Order.coheight_le_krullDim P
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at h
  rwa [WithBot.coe_natCast]

/-- This dimension computation does not need a regularity hypothesis on the
real region. Each frozen coordinate contributes exactly one to codimension. -/
theorem dim_exact [Fintype ι] (J : Finset ι) :
    dim (W.face J) = ((Fintype.card ι - J.card : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ (W.dim_lower J)
  induction J using Finset.induction_on with
  | empty => simpa using dim_le_card (W.face ∅)
  | @insert i J hi ih =>
    have hl := Finset.card_lt_univ_of_notMem hi
    rw [Finset.card_univ] at hl
    have hs : Fintype.card ι - J.card = Fintype.card ι - (insert i J).card + 1 := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    have h := (Order.coheight_add_one_le (W.face_lt_insert hi)).trans ih
    rw [hs, Nat.cast_add, Nat.cast_one] at h
    exact WithTop.le_of_add_le_add_right (α := ℕ) (z := (1 : ℕ∞)) (by simp) h

end Window
end Boundary
