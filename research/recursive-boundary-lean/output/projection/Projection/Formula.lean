import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import Boundary.ActualTrace

/-!
# Projecting nonnegative source frames

The projection theorem here is specialized to the reals in Image.
Only the 40 entries of the source frame are quantified out. The output
identity is a matrix equality with a nonzero determinant on the pivot
block, so there are no divisions in the formula presented for projection.
-/

noncomputable section

namespace Boundary.Pivot.Projection

open Boundary.Affine FourStep TauCeti MvPolynomial Set

attribute [local irreducible] Matrix.det

abbrev Entries := Fin 4 × Fin 10
abbrev Variables := Idx ⊕ Entries
abbrev R := MvPolynomial Variables ℝ
abbrev Labels := {s : Fin 4 → Fin 10 // StrictMono s}

def sourceP : Mat 4 10 R := Matrix.of fun i j => X (.inr (i,j))
def chartP : Mat 4 4 R := Matrix.of fun i j => X (.inl (i,j))
def productP (M : Data) : Mat 4 8 R := sourceP * M.map C
def pivotP (M : Data) := (productP M).submatrix id pcols
def freeP (M : Data) := (productP M).submatrix id fcols
def minorP (s : Labels) := (sourceP.submatrix id s.val).det
def formP (M : Data) (ij : Idx) := (pivotP M * chartP - freeP M) ij.1 ij.2

def formula (M : Data) : Set (Point Variables) :=
  ((⋂ s : Labels, {v | 0 ≤ eval v (minorP s)}) ∩
    (⋃ s : Labels, {v | 0 < eval v (minorP s)})) ∩
  ({v | eval v (pivotP M).det ≠ 0} ∩ (⋂ i : Idx, {v | eval v (formP M i) = 0}))

theorem formula_semialgebraic (M : Data) : IsSemialgebraic (formula M) :=
  ((IsSemialgebraic.iInter fun s => isSemialgebraic_eval_nonneg (minorP s)).inter
    (IsSemialgebraic.iUnion fun s => isSemialgebraic_eval_pos (minorP s))).inter
    ((isSemialgebraic_eval_ne_zero _).inter
      (IsSemialgebraic.iInter fun i => isSemialgebraic_eval_eq_zero (formP M i)))

def frame (u : Point Entries) : Source := Matrix.of fun i j => u (i,j)

theorem eval_source (x : Coord) (u : Point Entries) :
    sourceP.map (eval (Sum.elim x u)) = frame u := by
  ext i j
  simp [sourceP, frame]

theorem eval_chart (x : Coord) (u : Point Entries) :
    chartP.map (eval (Sum.elim x u)) = unflatten x := by
  ext i j
  simp [chartP, unflatten]

theorem eval_product (M : Data) (x : Coord) (u : Point Entries) :
    (productP M).map (eval (Sum.elim x u)) = frame u * M := by
  have hm : (M.map C).map (eval (Sum.elim x u)) = M := by
    ext i j
    simp
  rw [productP, Matrix.map_mul, eval_source, hm]

theorem eval_pivot (M : Data) (x : Coord) (u : Point Entries) :
    (pivotP M).map (eval (Sum.elim x u)) = piv (frame u * M) :=
  congrArg (fun Y : Frame => Y.submatrix id pcols) (eval_product M x u)

theorem eval_free (M : Data) (x : Coord) (u : Point Entries) :
    (freeP M).map (eval (Sum.elim x u)) = free (frame u * M) :=
  congrArg (fun Y : Frame => Y.submatrix id fcols) (eval_product M x u)

theorem eval_minor (x : Coord) (u : Point Entries) (s : Labels) :
    eval (Sum.elim x u) (minorP s) = ((frame u).submatrix id s.val).det := by
  rw [minorP, RingHom.map_det_submatrix, eval_source]

theorem eval_form (M : Data) (x : Coord) (u : Point Entries) (i j : Fin 4) :
    eval (Sum.elim x u) (formP M (i,j)) =
      (piv (frame u * M) * unflatten x) i j - free (frame u * M) i j := by
  rw [formP, Matrix.sub_apply, map_sub]
  change ((pivotP M * chartP).map (eval (Sum.elim x u))) i j -
    ((freeP M).map (eval (Sum.elim x u))) i j = _
  rw [Matrix.map_mul, eval_chart, eval_pivot, eval_free]

theorem eval_pivot_det (M : Data) (x : Coord) (u : Point Entries) :
    eval (Sum.elim x u) (pivotP M).det = (piv (frame u * M)).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (eval_pivot M x u)

theorem formula_iff (M : Data) (x : Coord) (u : Point Entries) :
    Sum.elim x u ∈ formula M ↔ SourceFrame (frame u) ∧
      (piv (frame u * M)).det ≠ 0 ∧ coord (frame u * M) = unflatten x := by
  simp only [formula, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq, eval_minor,
    eval_pivot_det]
  apply and_congr
  · constructor
    · rintro ⟨h, ⟨s, hs⟩⟩
      exact ⟨fun i hi => h ⟨i,hi⟩, s, s.property, hs⟩
    · rintro ⟨h,i,hi,hp⟩
      exact ⟨fun s => h s s.property, ⟨⟨i,hi⟩,hp⟩⟩
  · constructor
    · rintro ⟨hn, he⟩
      have hm : piv (frame u * M) * unflatten x = free (frame u * M) := by
        ext i j
        exact sub_eq_zero.mp ((eval_form M x u i j).symm.trans (he (i,j)))
      refine ⟨hn, ?_⟩
      rw [coord, ← hm, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)]
    · rintro ⟨hn, he⟩
      refine ⟨hn, ?_⟩
      rintro ⟨i,j⟩
      rw [eval_form, ← he, piv_mul_coord _ hn, sub_self]

theorem region_projection (M : Data) :
    region M = {x : Coord | ∃ u : Point Entries, Sum.elim x u ∈ formula M} := by
  ext x
  change (∃ A : Source, SourceFrame A ∧ rowSpace (A * M) = rowSpace (lift (unflatten x))) ↔ _
  rw [image_chart_iff]
  constructor
  · rintro ⟨A,h⟩
    exact ⟨(fun ij => A ij.1 ij.2), (formula_iff _ _ _).mpr h⟩
  · rintro ⟨u,hu⟩
    exact ⟨frame u, (formula_iff _ _ _).mp hu⟩

end Boundary.Pivot.Projection
