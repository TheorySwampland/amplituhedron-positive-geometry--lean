import Projection.Grass.Equation
import Projection.Coordinate
import Mathlib.Logic.Equiv.Fintype

/-!
# Standard affine charts on the whole target Grassmannian

Permute the columns of [I | Y]. The Plücker entry at the pivot tuple
is one. Single replacements recover all k times four coordinates.
-/

noncomputable section

namespace Boundary.Projective.Chart

open Set Matrix Projectivization Canonical

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {k : ℕ} (e : Positions k)

def pivot : Labels k := fun i => e.symm (.inl i)
def free : Fin 4 → Fin (k+4) := fun j => e.symm (.inr j)
def entry (ij : Index k) : Labels k := Function.update (pivot e) ij.1 (free e ij.2)

theorem extend_tuple (I : Labels k) (hi : Function.Injective I) :
    ∃ e : Positions k, pivot e = I := by
  let b : Positions k := finSumFinEquiv.symm
  have hb : Function.Injective (pivot b) := b.symm.injective.comp Sum.inl_injective
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ I hb hi
  exact ⟨σ.symm.trans b,funext hσ⟩

section Ring

variable {K : Type} [CommRing K]

def frame (y : Index k → K) : Mat k (k + 4) K :=
  (Matrix.fromCols (1 : Mat k k K) (Matrix.of fun i j => y (i,j))).submatrix id e

theorem frame_pivot (y : Index k → K) : (frame e y).submatrix id (pivot e) = 1 := by
  ext i j
  simp [frame,pivot]

theorem frame_free (y : Index k → K) :
    (frame e y).submatrix id (free e) = Matrix.of (fun i j => y (i,j)) := by
  ext i j
  simp [frame,free]

theorem frame_one (y : Index k → K) : detList (frame e y) (pivot e) = 1 := by
  rw [detList,frame_pivot,det_one]

theorem frame_entry (y : Index k → K) (ij : Index k) :
    detList (frame e y) (entry e ij) = y ij := by
  have hr := rebuild_detList (frame e y) (pivot e)
  rw [frame_pivot,adjugate_one,Matrix.one_mul] at hr
  exact (congrArg (fun A : Mat k (k+4) K => A ij.1 (free e ij.2)) hr).trans
    (congrArg (fun A : Mat k 4 K => A ij.1 ij.2) (frame_free e y))

end Ring

section Field

variable {K : Type} [Field K]

theorem frame_nonzero (y : Index k → K) : minors (frame e y) ≠ 0 :=
  fun h => one_ne_zero ((frame_one e y).symm.trans (congrFun h (pivot e)))

def param (y : Index k → K) : Projectivization K (Labels k → K) :=
  mk K _ (frame_nonzero e y)

theorem param_mem (y : Index k → K) : param e y ∈ affineOpen (pivot e) := by
  rw [param,mk_mem_affineOpen_iff]
  exact (frame_one e y).trans_ne one_ne_zero

theorem param_affine (y : Index k → K) :
    affine (pivot e) (param e y) = minors (frame e y) := by
  rw [param,affine_mk]
  funext i
  rw [show minors (frame e y) (pivot e) = 1 from frame_one e y,div_one]

theorem recover (y : Index k → K) (i : Index k) :
    affine (pivot e) (param e y) (entry e i) = y i := by
  rw [param_affine]
  exact frame_entry e y i

theorem param_injective : Function.Injective (param (K := K) e) := by
  intro x y h
  funext i
  rw [← recover e x i,h,recover]

theorem factor (Y : Mat k (k+4) K) (h : minors Y (pivot e) ≠ 0) :
    ∃ x : Index k → K, Y = Y.submatrix id (pivot e) * frame e x := by
  let P := Y.submatrix id (pivot e)
  let F := Y.submatrix id (free e)
  let A := P⁻¹ * F
  let x : Index k → K := fun ij => A ij.1 ij.2
  have hp : P.det ≠ 0 := h
  have hp' : P * (frame e x).submatrix id (pivot e) = P := by
    rw [frame_pivot,Matrix.mul_one]
  have hf' : P * (frame e x).submatrix id (free e) = F := by
    rw [frame_free]
    exact Matrix.mul_nonsing_inv_cancel_left P F (isUnit_iff_ne_zero.mpr hp)
  refine ⟨x,?_⟩
  ext i j
  obtain ⟨a|b,rfl⟩ := e.symm.surjective j
  · exact congrArg (fun M : Mat k k K => M i a) hp'.symm
  · exact congrArg (fun M : Mat k 4 K => M i b) hf'.symm

theorem range_param :
    Set.range (param (K := K) e) = Set.range encode ∩ affineOpen (pivot e) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(mem_range_encode _).mpr ⟨_,frame_nonzero e y,rfl⟩,param_mem _ _⟩
  · rintro ⟨hx,hi⟩
    obtain ⟨Y,hn,rfl⟩ := (mem_range_encode x).mp hx
    rw [mk_mem_affineOpen_iff] at hi
    obtain ⟨y,hy⟩ := factor e Y hi
    refine ⟨y,Eq.symm ((mk_eq_mk_iff' K _ _ hn (frame_nonzero e y)).mpr
      ⟨minors Y (pivot e),?_⟩)⟩
    funext I
    calc
      _ = ((Y.submatrix id (pivot e)) * (frame e y).submatrix id I).det :=
        (Matrix.det_mul _ _).symm
      _ = minors Y I := congrArg (fun A => minors A I) hy.symm

theorem pivot_of_mem {x : Projectivization K (Labels k → K)}
    (hx : x ∈ Set.range encode) {I : Labels k} (hi : x ∈ affineOpen I) :
    ∃ e : Positions k, pivot e = I := by
  obtain ⟨A,hA,rfl⟩ := (mem_range_encode x).mp hx
  rw [mk_mem_affineOpen_iff] at hi
  apply extend_tuple
  by_contra h
  obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp h
  exact hi (Matrix.det_zero_of_column_eq (M := A.submatrix id I) hn (by intro t; simp [he]))

theorem cover {x : Projectivization K (Labels k → K)} (hx : x ∈ Set.range encode) :
    ∃ e : Positions k, x ∈ Set.range (param e) := by
  obtain ⟨I,hI⟩ := exists_mem_affineOpen x
  obtain ⟨e,rfl⟩ := pivot_of_mem hx hI
  exact ⟨e,by rw [range_param];exact ⟨hx,hI⟩⟩

end Field

end Boundary.Projective.Chart
