import Boundary.Flag
import Boundary.Sign

/-!
# Selection of actual recursive boundary pairs in a real orthant

The faces below are complex prime varieties obtained from a rational chart.
A real boundary is computed from the region, before taking any complex closure.
The argument needs a one-sided exclusion against *all* other preimages.
-/

noncomputable section

open Filter Set Topology

namespace Boundary
open Boundary.Affine

variable {ι : Type}

def nonnegOn (K : Finset ι) (u : Point ι) : Prop := ∀ i ∈ K, 0 ≤ u i

/-- Local membership in the original region agrees with an orthant at every
point of the closed sector in the parameter window. -/
structure Orthant (W : Window ι) (K : Finset ι) (S : Set (Point ι)) : Prop where
  corner : ∀ i ∈ K, W.base i = 0
  model : ∀ u ∈ W.zone, nonnegOn K u → ∀ᶠ v in 𝓝 u, W.e v ∈ S ↔ nonnegOn K v

/-- Invariant carried by the recursion. No formula for the region away from
the patch is assumed. -/
structure Follows (W : Window ι) (K : Finset ι) (S : Set (Point ι))
    (J : Finset ι) (P : Variety ι) (T : Set (Point ι)) : Prop where
  included : J ⊆ K
  ambient : P ≤ W.face J
  subset : T ⊆ S
  contains : ∀ u ∈ W.zone, u ∈ slice W.base J → nonnegOn K u → W.e u ∈ T

def ambient (ι : Type) : Variety ι := ⟨⊥, Ideal.isPrime_bot⟩

theorem ambient_real (ι : Type) : realLocus (ambient ι) = univ := by
  unfold realLocus ambient
  simp [MvPolynomial.zeroLocus_bot]

namespace Orthant

variable {W : Window ι} {K J : Finset ι} {S T : Set (Point ι)} {P : Variety ι}

theorem initial (h : Orthant W K S) : Follows W K S ∅ (ambient ι) S :=
  ⟨Finset.empty_subset _, show (⊥ : Variety ι) ≤ W.face ∅ from bot_le, Subset.rfl,
    fun u hu _ ht => (h.model u hu ht).self_of_nhds.mpr ht⟩

theorem boundary_mem [DecidableEq ι] (h : Orthant W K S)
    (step : Follows W K S J P T) {i : ι} (hi : i ∈ K) (hn : i ∉ J)
    {u : Point ι} (hu : u ∈ W.zone) (hs : u ∈ slice W.base (insert i J))
    (ht : nonnegOn K u) : W.e u ∈ Affine.boundary P T := by
  have hsJ : u ∈ slice W.base J := fun j hj => hs j (Finset.mem_insert_of_mem hj)
  refine ⟨step.contains u hu hsJ ht, ?_⟩
  intro hint
  have hc : Continuous (Function.update u i) := continuous_const.update i continuous_id
  have hu0 : u i = 0 := (hs i (Finset.mem_insert_self _ _)).trans (h.corner i hi)
  have hg : Tendsto (Function.update u i) (𝓝[<] 0) (𝓝 u) := by
    have hg' := hc.continuousWithinAt (x := u i) (s := Iio (u i)) |>.tendsto
    rw [Function.update_eq_self, hu0] at hg'
    exact hg'
  have hnear : ∀ᶠ v in 𝓝 (W.e u), v ∈ realLocus P → v ∈ T :=
    eventually_nhdsWithin_iff.mp hint.2
  have hT := hg.eventually ((W.e.continuousAt (W.subset hu)).eventually hnear)
  have hU := hg.eventually (W.isOpen_zone.mem_nhds hu)
  have hM := hg.eventually (h.model u hu ht)
  obtain ⟨t, hneg, hv, hev, he⟩ :=
    (show ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 from self_mem_nhdsWithin).and
      (hU.and (hT.and hM)) |>.exists
  have hsl : Function.update u i t ∈ slice W.base J := by
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun heq => hn (heq ▸ hj))]
    exact hsJ j hj
  have hp := realLocus_anti step.ambient (W.face_mem hv hsl)
  have hn' := he.mp (step.subset (hev hp)) i hi
  rw [Function.update_self] at hn'
  exact hneg.not_ge hn'

/-- The strict remaining inequalities describe an open set in parameter space. -/
def active (W : Window ι) (K J : Finset ι) : Set (Point ι) :=
  {u | u ∈ W.zone ∧ ∀ i ∈ K, i ∉ J → 0 < u i}

theorem active_open (W : Window ι) (K J : Finset ι) : IsOpen (active W K J) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ K, i ∉ J → 0 < y i := by
    refine (eventually_all_finset K).mpr fun i hi => ?_
    by_cases hn : i ∉ J
    · exact ((continuous_apply i).continuousAt.eventually
        (lt_mem_nhds (hx.2 i hi hn))).mono fun y hy _ => hy
    · exact Eventually.of_forall fun _ h => (hn h).elim
  exact (W.isOpen_zone.eventually_mem hx.1).and he

theorem active_nonneg (h : Orthant W K S)
    {u : Point ι} (hu : u ∈ active W K J) (hs : u ∈ slice W.base J) :
    nonnegOn K u := by
  intro i hi
  by_cases hJ : i ∈ J
  · exact ((hs i hJ).trans (h.corner i hi)).ge
  · exact (hu.2 i hi hJ).le

variable [DecidableEq ι]

def perturb (J : Finset ι) (u : Point ι) (t : ℝ) : Point ι :=
  fun i => if i ∈ J then u i else u i + t

theorem tendsto_perturb (J : Finset ι) (u : Point ι) :
    Tendsto (perturb J u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have hc : Continuous (perturb J u) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ J
    · simp only [perturb, ite_eq_left hi]
      exact continuous_const
    · simp only [perturb, ite_eq_right hi]
      exact continuous_const.add continuous_id
  have h0 : perturb J u 0 = u := by ext i; simp [perturb]
  simpa only [h0] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

theorem eventually_active {u : Point ι} (hu : u ∈ W.zone)
    (hs : u ∈ slice W.base J) (ht : nonnegOn K u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), perturb J u t ∈ active W K J ∩ slice W.base J := by
  filter_upwards [(tendsto_perturb J u).eventually (W.isOpen_zone.mem_nhds hu),
    self_mem_nhdsWithin] with t hv hpos
  refine ⟨⟨hv, ?_⟩, ?_⟩
  · intro i hi hn
    simpa only [perturb, ite_eq_right hn] using add_pos_of_nonneg_of_pos (ht i hi) hpos
  · intro i hi
    simp [perturb, hi, hs i hi]

theorem active_nonempty (h : Orthant W K S) (J : Finset ι) :
    (active W K J ∩ slice W.base J).Nonempty := by
  have hb : nonnegOn K W.base := fun i hi => (h.corner i hi).ge
  obtain ⟨t, ht⟩ := (eventually_active (J := J) W.at_base (fun _ _ => rfl) hb).exists
  exact ⟨_, ht⟩

/-- The actual Euclidean boundary is dense in the indicated complex *child*
in the Zariski sense needed to include that child in its algebraic closure. -/
theorem boundary_le (h : Orthant W K S) (step : Follows W K S J P T)
    {i : ι} (hi : i ∈ K) (hn : i ∉ J) :
    equations (Affine.boundary P T) ≤ (W.face (insert i J)).asIdeal := by
  rw [W.face_eq_of_patch (active_open W K (insert i J)) (fun _ hx => hx.1)
      (h.active_nonempty _)]
  apply MvPolynomial.vanishingIdeal_anti_mono
  apply image_mono
  rintro _ ⟨u, ⟨hu, hs⟩, rfl⟩
  exact h.boundary_mem step hi hn hu.1 hs (h.active_nonneg hu hs)

theorem active_ri (h : Orthant W K S) (step : Follows W K S J P T)
    {i : ι} (hi : i ∈ K) (hn : i ∉ J) {u : Point ι}
    (hu : u ∈ active W K (insert i J)) (hs : u ∈ slice W.base (insert i J)) :
    W.e u ∈ ri (realLocus (W.face (insert i J)))
      (realLocus (W.face (insert i J)) ∩ Affine.boundary P T) := by
  have htar := W.e.map_source (W.subset hu.1)
  refine ⟨W.face_mem hu.1 hs, ?_⟩
  have ht : Tendsto W.e.symm (𝓝 (W.e u)) (𝓝 u) := by
    simpa only [W.e.left_inv (W.subset hu.1)] using (W.e.continuousAt_symm htar).tendsto
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [W.e.open_target.mem_nhds htar,
    ht.eventually ((active_open W K (insert i J)).mem_nhds hu)] with y hy hy' hQ
  have hsl := W.face_inv hy hQ
  refine ⟨hQ, ?_⟩
  simpa only [W.e.right_inv hy] using
    h.boundary_mem step hi hn hy'.1 hsl (h.active_nonneg hy' hsl)

theorem advance_of_closure_subset (h : Orthant W K S) (step : Follows W K S J P T)
    {i : ι} (hi : i ∈ K) (hn : i ∉ J) (hc : closure T ⊆ S) :
    Follows W K S (insert i J) (W.face (insert i J))
      (induced P T (W.face (insert i J))) := by
  refine ⟨Finset.insert_subset hi step.included, le_rfl, ?_, ?_⟩
  · intro y hy
    apply hc
    refine closure_mono ?_ hy.2
    intro z hz
    exact (mem_of_mem_nhdsWithin hz.1 hz.2).2.1
  · intro u hu hs ht
    refine ⟨W.face_mem hu hs, ?_⟩
    have hf := (W.e.continuousAt (W.subset hu)).tendsto.comp (tendsto_perturb (insert i J) u)
    exact mem_closure_of_tendsto hf <|
      (eventually_active hu hs ht).mono fun _ hv => h.active_ri step hi hn hv.1 hv.2

theorem advance (h : Orthant W K S) (step : Follows W K S J P T)
    {i : ι} (hi : i ∈ K) (hn : i ∉ J) (hc : IsClosed T) :
    Follows W K S (insert i J) (W.face (insert i J))
      (induced P T (W.face (insert i J))) :=
  h.advance_of_closure_subset step hi hn (hc.closure_eq.le.trans step.subset)

theorem component [Fintype ι] (h : Orthant W K S) (step : Follows W K S J P T)
    {i : ι} (hi : i ∈ K) (hn : i ∉ J) {n : ℕ} (hP : RegularRegion P T (n + 1))
    (hn' : n ≤ Fintype.card ι - (insert i J).card) :
    Component P T (W.face (insert i J)) := by
  apply hP.component (h.boundary_le step hi hn)
  exact (Nat.cast_le.mpr hn').trans (W.dim_lower _)

end Orthant
end Boundary
