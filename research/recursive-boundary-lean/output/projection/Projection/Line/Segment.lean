import Projection.Line.Rational
import Projection.Transport

/-!
# The closed interval from zero to infinity in the real projective line

The two coordinates are reciprocal. In either chart the interval is
the nonnegative half-line. The two omitted chart origins are the whole
real boundary.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Filter Projective Projectivization MvPolynomial

def vecHomeo (K : Type) [TopologicalSpace K] : K ≃ₜ V K where
  toFun := vec
  invFun u := u 0
  left_inv _ := rfl
  right_inv := vec_zero_apply
  continuous_toFun := continuous_vec
  continuous_invFun := continuous_apply 0

def scalar {K : Type} [Field K] (i : Fin 2) (z : K) : P K := param i (vec z)

theorem scalar_open {K : Type} [NontriviallyNormedField K] (i : Fin 2) :
    IsOpenEmbedding (scalar (K := K) i) :=
  (param_open i).comp (vecHomeo K).isOpenEmbedding

def segment : Set (P ℝ) := {x | 0 ≤ coord 0 x}
def positive : Set (P ℝ) := {x | 0 < coord 0 x}

theorem segment_iff (i : Fin 2) (x : P ℝ) : x ∈ segment ↔ 0 ≤ coord i x := by
  fin_cases i
  · rfl
  · change 0 ≤ coord 0 x ↔ 0 ≤ coord (other 0) x
    rw [coord_other,inv_nonneg]

theorem positive_iff (i : Fin 2) (x : P ℝ) : x ∈ positive ↔ 0 < coord i x := by
  fin_cases i
  · rfl
  · change 0 < coord 0 x ↔ 0 < coord (other 0) x
    rw [coord_other,inv_pos]

theorem param_segment (i : Fin 2) (u : V ℝ) : param i u ∈ segment ↔ 0 ≤ u 0 :=
  (segment_iff i _).trans (by rw [coord_param])

theorem param_positive (i : Fin 2) (u : V ℝ) : param i u ∈ positive ↔ 0 < u 0 :=
  (positive_iff i _).trans (by rw [coord_param])

theorem segment_chart (i : Fin 2) : scalar i ⁻¹' segment = Ici 0 :=
  Set.ext fun _ => param_segment i _

theorem positive_chart (i : Fin 2) : scalar i ⁻¹' positive = Ioi 0 :=
  Set.ext fun _ => param_positive i _

theorem axis_mem_segment (i : Fin 2) : axis ℝ i ∈ segment := (param_segment i 0).mpr le_rfl

theorem eq_of_scalar {A B : Set (P ℝ)} (h : ∀ i, scalar i ⁻¹' A = scalar i ⁻¹' B) : A = B := by
  ext x
  obtain ⟨i,hi⟩ := exists_mem_affineOpen x
  have he : scalar i (coord i x) = x := param_coord hi
  have hp : scalar i (coord i x) ∈ A ↔ scalar i (coord i x) ∈ B := Set.ext_iff.mp (h i) _
  rwa [he] at hp

theorem segment_interior : interior segment = positive := by
  apply eq_of_scalar
  intro i
  rw [(scalar_open i).isOpenMap.preimage_interior_eq_interior_preimage (scalar_open i).continuous,
    segment_chart,positive_chart,interior_Ici]

theorem segment_closure : closure positive = segment := by
  apply eq_of_scalar
  intro i
  rw [(scalar_open i).isOpenMap.preimage_closure_eq_closure_preimage (scalar_open i).continuous,
    segment_chart,positive_chart,closure_Ioi]

theorem segment_closed : IsClosed segment := segment_closure ▸ isClosed_closure

theorem segment_inside : inside univ segment = positive := by
  rw [Projective.inside_eq,show real (univ : Set (P ℂ)) = univ from rfl,
    ← segment_interior]
  ext x
  change (x ∈ (univ : Set (P ℝ)) ∧ segment ∈ 𝓝[univ] x) ↔ _
  rw [nhdsWithin_univ,mem_interior_iff_mem_nhds,and_iff_right (mem_univ _)]

theorem segment_regular : regularize univ segment = segment := by
  rw [Projective.regularize_eq,segment_inside,segment_closure]
  exact univ_inter _

theorem axis_boundary (i : Fin 2) : axis ℝ i ∈ boundary univ segment := by
  rw [Projective.boundary,segment_inside]
  exact ⟨axis_mem_segment i,fun h => (lt_irrefl (0 : ℝ)) ((param_positive i 0).mp h)⟩

theorem boundary_eq : boundary univ segment = Set.range (axis ℝ) := by
  refine Set.Subset.antisymm ?_ (range_subset_iff.mpr axis_boundary)
  rw [Projective.boundary,segment_inside]
  rintro x ⟨hx,hn⟩
  obtain ⟨i,hi⟩ := exists_mem_affineOpen x
  have hz := le_antisymm (not_lt.mp (mt (positive_iff i x).mpr hn)) ((segment_iff i x).mp hx)
  exact ⟨i,by have h := param_coord hi;rw [hz,vec_zero] at h;exact h⟩

theorem vector_segment {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    mk ℝ v hv ∈ segment ↔ 0 ≤ v 0 * v 1 := by
  rw [segment_iff 0,coord,affine_mk,other_zero]
  by_cases h : v 0 = 0
  · simp [h]
  have he : v 1 / v 0 * v 0 ^ 2 = v 0 * v 1 := by field_simp
  rw [← he,mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero h)]

theorem segment_signs : signs segment := by
  classical
  let q : MvPolynomial (Fin 2) ℝ := X 0 * X 1
  let T : Set (Fin 2 → ℝ) := {v | 0 ≤ v 0 * v 1}
  refine ⟨T,⟨{({q},∅),(∅,{q})},?_,?_⟩,?_⟩
  · intro a ha f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    have he : f = q := by rcases ha with rfl|rfl <;> simpa using hf
    subst f
    exact ⟨2,(isHomogeneous_X ℝ (0 : Fin 2)).mul (isHomogeneous_X _ _)⟩
  · intro v
    simp [q,T,le_iff_eq_or_lt]
  · intro x
    constructor
    · intro hx
      exact ⟨x.rep,(vector_segment x.rep_ne_zero).mp (by rwa [mk_rep]),x.rep_ne_zero,mk_rep x⟩
    · rintro ⟨v,hv,hn,rfl⟩
      exact (vector_segment hn).mpr hv

end Boundary.Canonical.Line
