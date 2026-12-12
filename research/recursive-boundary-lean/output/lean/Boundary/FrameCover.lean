import Boundary.TreeMap
import Boundary.Localization
import Mathlib.Logic.Equiv.Fintype

/-!
# Real graph charts cover the entire target Grassmannian

The pivot columns in the computational chart are fixed. A permutation of
the ambient axes moves any independent four columns into these positions.
The construction also gives a continuous choice of representatives through
any specified frame of a plane.
-/

noncomputable section

namespace Boundary.Pivot

open Set Topology Matrix Boundary.Affine

attribute [local irreducible] Matrix.det Matrix.inv

/-- A chart parametrization passing through the very same representative,
as opposed to an independently chosen representative of the same point. -/
theorem graph_through (Y : FullFrame) :
    ∃ (B : Mat 8 8 ℝ), B.det ≠ 0 ∧ ∃ U : Chart, U.det ≠ 0 ∧
      ∃ x : Coord, U * (lift (unflatten x) * B) = Y.val := by
  have hr : Y.val.rank = 4 := by
    rw [← Matrix.finrank_span_range_row]
    exact Y.property
  obtain ⟨I,hi,hI⟩ := (rank_iff_ordered_minor _).mp hr
  have hp : Function.Injective pcols := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair pcols I hp hi.injective
  let A := Y.val.submatrix id e
  let B := (1 : Mat 8 8 ℝ).submatrix e id
  have hB : B.det ≠ 0 := by
    unfold B
    rw [Matrix.det_permute,Matrix.det_one,mul_one]
    exact Int.cast_ne_zero.mpr (Equiv.Perm.sign e).ne_zero
  have hA : A * B = Y.val := by
    rw [show A * B = (Y.val * (1 : Mat 8 8 ℝ)).submatrix id id from
      (Matrix.submatrix_mul _ _ id e id e.bijective).symm,Matrix.mul_one]
    rfl
  have hU : (piv A).det ≠ 0 := by
    have huv : piv A = Y.val.submatrix id I := by
      ext i j
      change Y.val i (e (pcols j)) = Y.val i (I j)
      rw [he]
    rwa [huv]
  refine ⟨B,hB,piv A,hU,flatten (coord A),?_⟩
  rw [unflatten_flatten,← Matrix.mul_assoc,mul_lift_coord _ hU,hA]

theorem plane_chart (p : Plane) :
    ∃ B : Mat 8 8 ℝ, ∃ hB : B.det ≠ 0, p ∈ range (graphPoint B hB) := by
  obtain ⟨Y,rfl⟩ := plane_surjective p
  obtain ⟨B,hB,U,hu,x,he⟩ := graph_through Y
  refine ⟨B,hB,x,Plane.ext ?_⟩
  change rowSpace (lift (unflatten x) * B) = rowSpace Y.val
  rw [← he,rowSpace_mul_left _ _ hu]

theorem plane_atlas : Nonempty (ChartedSpace Coord Plane) := by
  have hc : ∀ p : Plane, ∃ e : OpenPartialHomeomorph Plane Coord, p ∈ e.source := by
    intro p
    obtain ⟨B,hb,hp⟩ := plane_chart p
    refine ⟨((graphPoint_isOpenEmbedding B hb).toOpenPartialHomeomorph _).symm,?_⟩
    change p ∈ ((graphPoint_isOpenEmbedding B hb).toOpenPartialHomeomorph _).target
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  choose e he using hc
  exact ⟨⟨Set.range e,e,he,fun p => ⟨p,rfl⟩⟩⟩

def coordinateHomeomorph : Coord ≃ₜ EuclideanSpace ℝ (Fin 16) :=
  let e : Idx ≃ Fin 16 := Fintype.equivOfCardEq (by simp [Idx])
  (Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).trans
    (EuclideanSpace.equiv (Fin 16) ℝ).toHomeomorph.symm

theorem ambient_atlas : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 16)) Plane) :=
  atlas_change_model coordinateHomeomorph plane_atlas

theorem open_atlas {S : Set Plane} (hs : IsOpen S) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 16)) S) := by
  obtain ⟨atlas⟩ := ambient_atlas
  rcases isEmpty_or_nonempty S with h|h
  · exact ⟨ChartedSpace.empty _ _⟩
  · let e := hs.isOpenEmbedding_subtypeVal.singletonChartedSpace
    exact ⟨ChartedSpace.comp _ Plane _⟩

end Boundary.Pivot
