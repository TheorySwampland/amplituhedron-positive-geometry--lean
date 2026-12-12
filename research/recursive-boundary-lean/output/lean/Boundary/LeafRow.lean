import Boundary.Extension
import Boundary.Source
import Boundary.Normalize
import Boundary.Basis
import Boundary.Flatten

/-!
# From the sparse four-wall source to the cubic rank equations

In the pivot chart the upper and lower rows are obtained by left
multiplication by the inverse pivot block. Eliminating the two lower rows
from each original spanning row therefore leaves a linear combination of
the two upper free rows. Its coefficients are the actual central entries
of that spanning row, including the contributions of the last two external
vectors. This proof does not assume that those two vectors have zero
central coordinates.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix
open Transversal (project e₄ e₅ Valid)
open Reach (Leaf Columns)

attribute [local irreducible] Positive Matrix.det

/-- The last six entries, after dropping the central pair. -/
def leafPart (Y : Frame) (i : Fin 4) : Leaf := fun j => Y i j.succ.succ

/-- This equation only needs the graph relation, not a sign condition. -/
theorem project_row {Y : Frame} {y : Chart} (h : piv Y * y = free Y) (i : Fin 4) :
    Y i 0 • topRow (flatten y) 0 + Y i 1 • topRow (flatten y) 1 =
      project (bottomExt (flatten y)) (leafPart Y i) := by
  funext j
  have he : (piv Y * y) i j = free Y i j := congrArg (fun M : Chart => M i j) h
  rw [Matrix.mul_apply, Fin.sum_univ_four] at he
  change Y i 0 * y 0 j + Y i 1 * y 1 j =
    leafPart Y i j.castSucc.castSucc - bottomExt (flatten y) (j.castAdd 2) 0 * leafPart Y i 4 -
      bottomExt (flatten y) (j.castAdd 2) 1 * leafPart Y i 5
  rw [bottomExt_free]
  have hfree : free Y i j = leafPart Y i j.castSucc.castSucc := by
    fin_cases j <;> rfl
  rw [hfree] at he
  change Y i 0 * y 0 j + Y i 1 * y 1 j + Y i 6 * y 2 j + Y i 7 * y 3 j =
    leafPart Y i j.castSucc.castSucc at he
  change Y i 0 * y 0 j + Y i 1 * y 1 j =
    leafPart Y i j.castSucc.castSucc - y 2 j * Y i 6 - y 3 j * Y i 7
  linear_combination he

/-- Expand only the last two rows in the external basis. -/
theorem leafPart_mul {Z : Data} (hZ : headBlock (n := 8) Z = 1) (C : Source)
    (i : Fin 4) (j : Fin 6) :
    leafPart (C * Z) i j =
      C i j.succ.succ.castSucc.castSucc + C i 8 * Z 8 j.succ.succ +
        C i 9 * Z 9 j.succ.succ := by
  unfold leafPart
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have e (r : Fin 8) : Z r.castSucc.castSucc j.succ.succ = (1 : Mat 8 8 ℝ) r j.succ.succ :=
    congrArg (fun A : Mat 8 8 ℝ => A r j.succ.succ) hZ
  simp only [e, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] <;> rfl

/-- The four leaf rows in the six-dimensional space before eliminating the
two-dimensional subspace. -/
def leafRows (u v : Leaf) (x : Fin 4 → ℝ) : Fin 4 → Leaf :=
  ![![1, x 0, 0, 0, 0, 0], ![0, 0, 1, x 1, 0, 0], e₄ + x 2 • e₅, u + x 3 • v]

set_option maxHeartbeats 500000 in
theorem leafPart_sparse {Z : Data} (hZ : headBlock (n := 8) Z = 1)
    (a b x : Fin 4 → ℝ) (i : Fin 4) :
    leafPart (sparse a b x * Z) i =
      leafRows (fun j => Z 8 j.succ.succ) (fun j => Z 9 j.succ.succ) x i := by
  funext j
  have hj : j.succ.succ.castSucc.castSucc = (![2, 3, 4, 5, 6, 7] : Fin 6 → Fin 10) j := by
    fin_cases j <;> rfl
  rw [leafPart_mul hZ, hj]
  fin_cases i <;> fin_cases j <;>
    norm_num [sparse, core, slot, leafWeight, leafRows, e₄, e₅, Matrix.cons_val]

theorem project_leafRows (E : Columns) (u v : Leaf) (x : Fin 4 → ℝ) (i : Fin 4) :
    project E (leafRows u v x i) = projectedLeaves E u v x i := by
  fin_cases i
  · funext j
    fin_cases j <;> norm_num [project, leafRows, projectedLeaves]
  · funext j
    fin_cases j <;> norm_num [project, leafRows, projectedLeaves]
  · rfl
  · rfl

/-- The generating-set property follows from the actual sparse image,
regardless of its two auxiliary graph pivots. -/
theorem fourLeafRows_sparse {Z : Data} (hZ : headBlock (n := 8) Z = 1)
    {a b x : Fin 4 → ℝ} (h : (piv (sparse a b x * Z)).det ≠ 0) :
    FourLeafRows (fun j => Z 8 j.succ.succ) (fun j => Z 9 j.succ.succ)
      (flatten (coord (sparse a b x * Z))) := by
  refine ⟨fun i => (sparse a b x * Z) i 0, fun i => (sparse a b x * Z) i 1, x,
    fun i => ?_⟩
  rw [project_row (piv_mul_coord _ h), leafPart_sparse hZ, project_leafRows]

theorem fourLeafRows_normalized_sparse {Z : Data} (hZ : Positive Z)
    {a b x : Fin 4 → ℝ} (h : (piv (sparse a b x * normalized Z)).det ≠ 0) :
    FourLeafRows (leafNine Z) (leafTen Z)
      (flatten (coord (sparse a b x * normalized Z))) :=
  fourLeafRows_sparse (headBlock_normalized (n := 8) (Z := Z) hZ) h

/-- Left multiplication by an invertible frame change has no effect on the
rank equations. -/
theorem fourLeafRows_changeFrame {Z : Data} (hZ : Positive Z)
    {a b x : Fin 4 → ℝ} {U : Chart} (hU : U.det ≠ 0)
    (h : (piv (U * (sparse a b x * normalized Z))).det ≠ 0) :
    FourLeafRows (leafNine Z) (leafTen Z)
      (flatten (coord (U * (sparse a b x * normalized Z)))) := by
  rw [coord_mul_left _ _ hU]
  rw [piv_mul_left, Matrix.det_mul, mul_ne_zero_iff] at h
  exact fourLeafRows_normalized_sparse hZ h.2

open Affine Filter Topology

/-- The full sparse chart image, allowing arbitrary real core entries and
leaf ratios. This superset of the strictly positive patch is useful for
a closure bound independent of choices in the recursion. -/
def sparseGraph (M : Data) : Set Coord :=
  {y | ∃ a b x : Fin 4 → ℝ, (piv (sparse a b x * M)).det ≠ 0 ∧
    y = flatten (coord (sparse a b x * M))}

/-- The upper bound on the real locus of the actual complex closure of
the unrestricted sparse chart. No primeness or chosen component is needed. -/
theorem sparseGraph_central {Z : Data} (hZ : Positive Z) {y : Coord}
    (hv : Valid (bottomExt y) (leafNine Z) (leafTen Z))
    (hy : cx y ∈ MvPolynomial.zeroLocus ℂ (equations (sparseGraph (normalized Z)))) :
    central y := by
  apply central_of_rowEquations hv
  refine rowEquations_of_vanishing (T := sparseGraph (normalized Z)) ?_ hy ⟨hv.h3, hv.h4⟩
  rintro _ ⟨a, b, x, hp, rfl⟩
  exact (fourLeafRows_normalized_sparse hZ hp).equations

/-- The neighborhood is taken in the ordinary ambient topology.
The actual lower inclusion of central points uses a separate degeneration. -/
theorem sparseGraph_central_near {Z : Data} (hZ : Positive Z) {p : Coord}
    (hv : Valid (bottomExt p) (leafNine Z) (leafTen Z)) :
    ∀ᶠ y in 𝓝 p,
      cx y ∈ MvPolynomial.zeroLocus ℂ (equations (sparseGraph (normalized Z))) → central y := by
  have hnear := Valid.eventually (p := p) (E := bottomExt)
    (u := fun _ => leafNine Z) (v := fun _ => leafTen Z) hv
    continuous_bottomExt.continuousAt continuousAt_const continuousAt_const
  exact hnear.mono fun _ h => sparseGraph_central hZ h

end Boundary.Pivot
