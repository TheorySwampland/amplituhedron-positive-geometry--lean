import Projection.Line.Segment

/-! # The complete list of the interval's projective A.1 boundary pairs -/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Projective

def vertex (i : Fin 2) : Set (P ℂ) := {Projective.inclusion (axis ℝ i)}

theorem vertex_eq (i : Fin 2) : vertex i = {axis ℂ i} := by rw [vertex,axis_inclusion]

theorem piece_vertex (i : Fin 2) : piece univ segment (vertex i) = {axis ℝ i} := by
  rw [piece,vertex,real_point,inter_eq_self_of_subset_left
    (singleton_subset_iff.mpr (axis_boundary i)),point_regularize]

theorem endpoint_inside (i : Fin 2) :
    inside (vertex i) (piece univ segment (vertex i)) = {axis ℝ i} := by
  rw [piece_vertex,vertex,point_inside]

theorem endpoint_unique (i : Fin 2) :
    Nonempty (Unique (inside (vertex i) (piece univ segment (vertex i)))) := by
  rw [endpoint_inside]
  exact ⟨inferInstance⟩

local instance : TopologicalSpace (P ℂ) := zariski _
local instance : T1Space (P ℂ) := zariski_t1

theorem algebraic_eq : algebraic univ segment = range (axis ℂ) := by
  have he : Projective.inclusion ∘ axis ℝ = axis ℂ := funext axis_inclusion
  rw [algebraic,boundary_eq,← range_comp,he,(finite_range _).isClosed.closure_eq]

theorem finite_component {A Y : Set (P ℂ)} (hf : A.Finite) (hy : Y ⊆ A) :
    (Subtype.val : A → P ℂ) ⁻¹' Y ∈ irreducibleComponents A ↔ ∃ x ∈ A, Y = {x} := by
  let _ := hf.fintype
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.1.1
    have hs := (Set.toFinite _).isDiscrete.subsingleton_of_isPreirreducible h.1.2
    refine ⟨x.val,x.property,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
    exact fun y hm => congrArg Subtype.val (hs (x := ⟨y,hy hm⟩) hm hx)
  · rintro ⟨x,hx,rfl⟩
    let p : A := ⟨x,hx⟩
    rw [show (Subtype.val : A → P ℂ) ⁻¹' {x} = {p} from
      Set.ext fun y => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩]
    refine ⟨isIrreducible_singleton,fun D hD hl => ?_⟩
    have hs := (Set.toFinite D).isDiscrete.subsingleton_of_isPreirreducible hD.2
    exact fun y hy => hs hy (hl (mem_singleton p))

theorem divisor_iff (Y : Set (P ℂ)) : divisor univ segment Y 0 ↔ ∃ i, Y = vertex i := by
  rw [divisor,algebraic_eq]
  constructor
  · rintro ⟨hs,hc,_⟩
    obtain ⟨_,⟨i,rfl⟩,he⟩ := (finite_component (finite_range _) hs).mp hc
    exact ⟨i,he.trans (vertex_eq i).symm⟩
  · rintro ⟨i,rfl⟩
    rw [vertex_eq]
    have h : axis ℂ i ∈ range (axis ℂ) := mem_range_self _
    have hs := singleton_subset_iff.mpr h
    exact ⟨hs,(finite_component (finite_range _) hs).mpr ⟨_,h,rfl⟩,dimension_point _⟩

theorem vertex_divisor (i : Fin 2) : divisor univ segment (vertex i) 0 :=
  (divisor_iff _).mpr ⟨i,rfl⟩

theorem interval_no_other_poles : NoOtherPoles dlog univ segment := by
  intro p _ hp
  have he (i : Fin 2) := hp _ (vertex_divisor i)
  rw [dlog_poles]
  exact ⟨fun h => he 0 (by rw [vertex_eq,h];rfl),fun h => he 1 (by rw [vertex_eq,h];rfl)⟩

end Boundary.Canonical.Line
