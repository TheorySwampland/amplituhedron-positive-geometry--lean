import Boundary.Trace
import Boundary.Defect
import Boundary.TwelvePatch

/-!
# Two open patches in one and the same iterated real trace

The four cuts below are the explicit primes of the rational face flag.
This theorem does not assume that recursion succeeds up to any depth.
Whether each cut must be visited by P1 is a separate component question.
-/

noncomputable section

namespace Boundary.Pivot

open Filter Topology Set Boundary.Affine FourStep

attribute [local irreducible] Positive Matrix.det
attribute [local irreducible] normalized Matrix.inv
set_option maxRecDepth 4096

variable {M Z : Data}

theorem bracket_nonneg_of_mem_closure (hM : Positive M) (hI : InBasis M)
    {y : Coord} (hy : y ∈ closure (region M)) (i : Fin 4) :
    0 ≤ bracket (lift (unflatten y)) M (wallLabels i) := by
  let f := fun z : Coord => bracket (lift (unflatten z)) M (wallLabels i)
  have hc : Continuous f :=
    continuous_bracket (continuous_lift.comp continuous_unflatten) continuous_const (wallLabels i)
  have hs : region M ⊆ {z | 0 ≤ f z} := fun _ hz => bracket_lift_nonneg hI hM hz i
  exact closure_minimal hs (isClosed_le continuous_const hc) hy

theorem reflect_outside_closure (hM : Positive M) (hI : InBasis M)
    {a b x : Fin 4 → ℝ} (h : StrictCore a b x) {r : ℝ} (hr : 0 < r) :
    reflect (flatten (coord (openSource a b x ![0,0,0,r] * M))) ∉ closure (region M) := by
  let t : Fin 4 → ℝ := ![0,0,0,r]
  have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> simp [t, hr.le]
  have hd := bracket_openSource_denominator hM h ht
  have hn := bracket_openSource_pos hM h ht 3 hr
  have hpiv : (piv (openSource a b x t * M)).det ≠ 0 := by
    rw [denominatorLabels, bracket_denominator _ hI] at hd
    exact hd.ne'
  have hpos := div_pos hn hd
  rw [denominatorLabels, bracket_ratio _ _ hI hpiv] at hpos
  intro hc
  have hex := bracket_nonneg_of_mem_closure hM hI hc 3
  rw [bracket_reflect hI, unflatten_flatten] at hex
  exact (not_lt_of_ge hex) (neg_neg_of_pos hpos)

theorem third_trace_subset (hM : Positive M) (hI : InBasis M) :
    Reach.thirdChart M ⊆ S₃ (window hM hI) (region M) := by
  rintro _ ⟨a, b, x, r, hc, hr, _, rfl⟩
  let t : Fin 4 → ℝ := ![0,0,0,r]
  have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> simp [t, hr.le]
  rw [← actual_map hM hI hc]
  have f := (real_traces (actual_orthant hM hI)).three
  refine f.contains _ (param_in_zone hM hI hc ht) (slice_third ?_)
    (nonnegOn_walls.mpr fun i => (param_opening_nonneg_iff hc t i).mpr (ht i))
  intro i hi
  apply (param_opening_zero_iff hc t i).mpr
  fin_cases i <;> first | rfl | exact False.elim ((lt_irrefl _) hi)

theorem trace_boundary (hM : Positive M) (hI : InBasis M)
    {y : Coord} (hcent : central y) (hcl : y ∈ closure (Reach.thirdChart M)) :
    y ∈ Affine.boundary ((window hM hI).face third)
      (S₃ (window hM hI) (region M)) := by
  have hs : IsClosed (S₃ (window hM hI) (region M)) :=
    (realLocus_closed _).inter isClosed_closure
  apply boundary_of_reflected hcent hcl hs (third_trace_subset hM hI)
  rintro _ ⟨a,b,x,r,h,hr,_,rfl⟩
  obtain ⟨-, v, hv, hop, he⟩ := reflect_third hI hM h hr
  refine ⟨?_, fun ht => reflect_outside_closure hM hI h hr
    ((real_traces (actual_orthant hM hI)).three.subset ht)⟩
  rw [he]
  exact third_locus hM hI v hv hop

/-- This conclusion uses the geometric definition of the third real trace,
without assuming closedness of the initial image or successful recursion. -/
theorem boundary_of_trace (hM : Positive M) (hi : InBasis M) (hZ : Positive Z)
    (he : M = normalized Z) (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g) :
    ∀ᶠ y in 𝓝 referencePoint, central y →
      y ∈ Affine.boundary ((window hM hi).face third) (S₃ (window hM hi) (region M)) := by
  refine (OpenData.near_referencePoint ho).mono ?_
  intro y hy hcent
  apply trace_boundary hM hi hcent
  rw [he]
  simpa only [centralGraph_bottom hcent] using hy.mem_thirdChart_closure hZ

def HasPatch (S : Set Coord) (n : ℕ) : Prop :=
  ∃ U : Set Coord, IsOpen U ∧ ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧
    Nonempty ((S ∩ U : Set Coord) ≃ₜ V)

def fourthInterior (hM : Positive M) (hi : InBasis M) : Set Coord :=
  ri (realLocus ((window hM hi).face walls)) (S₄ (window hM hi) (region M))

def TwoPatches (M : Data) : Prop :=
  ∀ (hM : Positive M) (hi : InBasis M),
    dim ((window hM hi).face walls) = 12 ∧
    HasPatch (fourthInterior hM hi) 8 ∧ HasPatch (fourthInterior hM hi) 12 ∧
    ¬ Nonempty (ChartedSpace (Fin 12 → ℝ) (fourthInterior hM hi))

theorem two_patches (hZ : Positive Z) (he : M = normalized Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) : TwoPatches M := by
  intro hM hi
  have h := actual_orthant hM hi
  have ht := (real_traces h).four
  obtain ⟨_, U, hu, _, hU⟩ := h.with_closure.last_face_patch ht
    (Fintype.equivOfCardEq ((Fintype.card_fin 12).trans free_card.symm))
  have hb := boundary_of_trace hM hi hZ he ho
  let Q := (window hM hi).face walls
  have hQ : Q.asIdeal = equations (Reach.fourthChart (normalized Z)) := by
    have hw : (window hM hi).patch walls = Reach.fourthChart M :=
      Set.ext fun y => fourth_patch hM hi (y := y)
    rw [← he]
    exact congrArg equations hw
  have hr : ∀ᶠ y in 𝓝 referencePoint, y ∈ realLocus Q → rowEquations (leafNine Z) (leafTen Z) y := by
    apply eventually_rowEquations_of_fourLeafRows hQ _ ho.self_of_nhds.valid_referencePoint
    rintro _ ⟨a,b,x,_,hp,rfl⟩
    exact fourLeafRows_normalized_sparse hZ hp
  have hh : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), centralGraph g ∈ realLocus Q :=
    hc.mono fun _ hg => closure_minimal (subset_realLocus_iff.mpr hQ.le)
      (realLocus_closed Q) (hg.mem_fourthChart_closure hZ)
  obtain ⟨_, W, hw, _, hW⟩ := fourth_patch_of_two_graphs hh ho.self_of_nhds hr hb
  refine ⟨?_, ⟨W,hw,hW⟩, ⟨U,hu,hU⟩, ?_⟩
  · rw [Window.dim_exact, show walls.card = 4 by decide]
    norm_num [Idx, Fintype.card_prod]
  · exact not_chart_of_central_patch (by decide : 8 < 12)
      (referencePoint_mem_of_eventually hh)
      (eventually_central_of_rowEquations ho.self_of_nhds.valid_referencePoint hr) hb

theorem open_two_patches :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ Positive (normalized Z) ∧
      InBasis (normalized Z) ∧ TwoPatches (normalized Z) := by
  refine eventually_bothData.mono ?_
  intro Z h
  exact ⟨h.1,normalized_positive (n := 8) h.1,headBlock_normalized (n := 8) h.1,
    two_patches h.1 rfl h.2.1 h.2.2⟩

end Boundary.Pivot
