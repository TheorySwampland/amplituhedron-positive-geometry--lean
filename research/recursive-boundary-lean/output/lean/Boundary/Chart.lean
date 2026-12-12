import Boundary.Affine
import Boundary.Leaf
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Sixteen real coordinates in the pivot chart

The pivot columns have labels 1, 2, 7, 8 in that order. Columns 3, 4, 5,
6 are free. In this chart the plane contains the two central vectors
precisely when the first two free rows vanish. The last two free rows,
written by columns, then determine the plane.
-/

noncomputable section

namespace Boundary

abbrev Idx := Fin 4 × Fin 4
abbrev Coord := Affine.Point Idx

def topRow (y : Coord) (i : Fin 2) : Fin 4 → ℝ := fun j ↦ y (i.castAdd 2, j)

def bottom (y : Coord) : Fin 4 → Fin 2 → ℝ := fun j a ↦ y (a.succ.succ, j)

/-- The normalized two-row frame in the quotient by the two central vectors. -/
def bottomExt (y : Coord) : Reach.Columns :=
  ![bottom y 0, bottom y 1, bottom y 2, bottom y 3, ![1, 0], ![0, 1]]

@[simp] theorem bottomExt_free (y : Coord) (j : Fin 4) :
    bottomExt y (j.castAdd 2) = bottom y j := by
  fin_cases j <;> rfl

@[simp] theorem bottomExt_four (y : Coord) : bottomExt y 4 = ![1, 0] := rfl

@[simp] theorem bottomExt_five (y : Coord) : bottomExt y 5 = ![0, 1] := rfl

def central (y : Coord) : Prop := ∀ i : Fin 2, topRow y i = 0

/-- Insert a normalized two-row frame under the two fixed central rows. -/
def centralPoint (E : Reach.Columns) : Coord :=
  fun ij ↦ (![0, 0, E (ij.2.castAdd 2) 0, E (ij.2.castAdd 2) 1] : Fin 4 → ℝ) ij.1

@[simp] theorem central_centralPoint (E : Reach.Columns) : central (centralPoint E) := by
  intro i
  fin_cases i <;> rfl

theorem bottomExt_centralPoint (E : Reach.Columns) (h4 : E 4 = ![1, 0])
    (h5 : E 5 = ![0, 1]) : bottomExt (centralPoint E) = E := by
  funext i a
  fin_cases i
  · fin_cases a <;> rfl
  · fin_cases a <;> rfl
  · fin_cases a <;> rfl
  · fin_cases a <;> rfl
  · exact congrFun h4.symm a
  · exact congrFun h5.symm a

theorem centralPoint_bottomExt {y : Coord} (hy : central y) :
    centralPoint (bottomExt y) = y := by
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i
  · exact (congrFun (hy 0) j).symm
  · exact (congrFun (hy 1) j).symm
  · exact congrFun (bottomExt_free y j) 0
  · exact congrFun (bottomExt_free y j) 1

theorem continuous_bottom : Continuous bottom :=
  continuous_pi fun j ↦ continuous_pi fun a ↦ continuous_apply (a.succ.succ, j)

theorem continuous_bottomExt : Continuous bottomExt := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact (continuous_pi_iff.mp continuous_bottom) 0
  · exact (continuous_pi_iff.mp continuous_bottom) 1
  · exact (continuous_pi_iff.mp continuous_bottom) 2
  · exact (continuous_pi_iff.mp continuous_bottom) 3
  · exact continuous_const
  · exact continuous_const

theorem continuous_centralPoint : Continuous centralPoint := by
  apply continuous_pi
  rintro ⟨i, j⟩
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply 0).comp (continuous_apply (j.castAdd 2))
  · exact (continuous_apply 1).comp (continuous_apply (j.castAdd 2))

/-- Read the lower two free rows in row-major order. -/
def bottomEight (y : Coord) : Fin 8 → ℝ :=
  fun k ↦ let ij := (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8).symm k
          bottom y ij.2 ij.1

theorem continuous_bottomEight : Continuous bottomEight :=
  continuous_pi fun k ↦
    let ij := (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8).symm k
    continuous_apply (ij.1.succ.succ, ij.2)

/-- The eight coordinates separate *every* pair of points with vanishing
upper rows. No rank assumption on the lower free rows is needed. -/
theorem bottomEight_injOn_central : Set.InjOn bottomEight {y | central y} := by
  intro x hx y hy he
  have hb (j : Fin 4) (a : Fin 2) : bottom x j a = bottom y j a := by
    simpa only [bottomEight, Equiv.symm_apply_apply] using congrFun he (finProdFinEquiv (a, j))
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i
  · exact (congrFun (hx 0) j).trans (congrFun (hy 0) j).symm
  · exact (congrFun (hx 1) j).trans (congrFun (hy 1) j).symm
  · exact hb j 0
  · exact hb j 1

end Boundary
