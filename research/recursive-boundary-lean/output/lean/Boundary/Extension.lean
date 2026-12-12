import Boundary.RowEquation
import Boundary.MatrixRational

/-!
# Extending the transversal obstruction to the full real locus

The two graph pivots are allowed to vanish on part of the generating set.
Multiplying polynomial numerators by their product gives complex equations
on the whole generating set. Off the two pivot hypersurfaces these yield
the original rank constraints on every point of the affine real locus.
-/

noncomputable section

namespace Boundary.Transversal
open Matrix
open Boundary.Reach (Vec minor)

/-- Projection to the first coordinate block. Its kernel is the second axis. -/
def firstMap : V →ₗ[ℝ] Vec where
  toFun x := ![x 0, x 1]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

/-- Projection to the second coordinate block. Its kernel is the first axis. -/
def secondMap : V →ₗ[ℝ] Vec where
  toFun x := ![x 2, x 3]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

/-- A linear map with the given graph as kernel. -/
def residualMap (A : Block) : V →ₗ[ℝ] Vec where
  toFun := residual A
  map_add' x y := by
    funext i
    fin_cases i <;> simp [residual, fstImage, sndImage] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [residual, fstImage, sndImage] <;> ring

/-- The plane meets the specified kernel in a projective point. -/
def Meets (P : Submodule ℝ V) (f : V →ₗ[ℝ] Vec) : Prop :=
  ∃ z ∈ P, z ≠ (0 : V) ∧ f z = 0

/-- A real two-dimensional subspace meeting both axes and both graphs. -/
structure Common (P : Submodule ℝ V) (A B : Block) : Prop where
  dim : Module.finrank ℝ P = 2
  axis₁ : Meets P secondMap
  axis₂ : Meets P firstMap
  graph₃ : Meets P (residualMap A)
  graph₄ : Meets P (residualMap B)

set_option maxHeartbeats 500000 in
theorem Meets.minor_zero {P : Submodule ℝ V} {f : V →ₗ[ℝ] Vec}
    (h : Meets P f) (hp : Module.finrank ℝ P = 2)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    minor (f x) (f y) = 0 := by
  obtain ⟨z, hz, hn, hf⟩ := h
  let g := f.domRestrict P
  let M : Block := Matrix.of ![f x, f y]
  have hle : Submodule.span ℝ (Set.range M.row) ≤ LinearMap.range g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨⟨x, hx⟩, rfl⟩
    · exact ⟨⟨y, hy⟩, rfl⟩
  have hd := Submodule.finrank_mono hle
  by_contra hu
  have hdet : M.det ≠ 0 := by rw [Matrix.det_fin_two]; exact hu
  rw [Matrix.finrank_span_range_row, Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hd
  have hv : Module.finrank ℝ Vec = 2 := by rw [Module.finrank_pi, Fintype.card_fin]
  have he : LinearMap.range g = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact (Submodule.finrank_le _).antisymm (hv.le.trans hd)
  have hi : Function.Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g)
      (hp.trans hv.symm)).mpr (LinearMap.range_eq_top.mp he)
  have hz0 : (⟨z, hz⟩ : P) = 0 := hi (show g ⟨z, hz⟩ = g 0 from hf.trans (map_zero g).symm)
  exact hn (congrArg Subtype.val hz0)

theorem system_apply (A B : Block) (x y : V) :
    (system A B x) *ᵥ y =
      ![minor (firstMap x) (firstMap y), minor (secondMap x) (secondMap y),
        minor (residualMap A x) (residualMap A y), minor (residualMap B x) (residualMap B y)] := by
  funext i
  fin_cases i <;>
    simp [system, Matrix.mulVec, dotProduct, Fin.sum_univ_four, graphRow, firstMap,
      secondMap, residualMap, minor, residual, fstImage, sndImage] <;> ring

/-- This direction is polynomial on the quotient chart. No sign test is used. -/
theorem Common.rank {A B : Block} {P : Submodule ℝ V} (h : Common P A B)
    {x : V} (hx : x ∈ P) : (system A B x).rank ≤ 2 := by
  have hle : P ≤ LinearMap.ker (system A B x).mulVecLin := by
    intro y hy
    change (system A B x) *ᵥ y = 0
    rw [system_apply, h.axis₂.minor_zero h.dim hx hy, h.axis₁.minor_zero h.dim hx hy,
      h.graph₃.minor_zero h.dim hx hy, h.graph₄.minor_zero h.dim hx hy]
    funext j
    fin_cases j <;> rfl
  have hd := Submodule.finrank_mono hle
  rw [h.dim] at hd
  have hnull := (system A B x).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hnull
  have hbound : (system A B x).rank + 2 ≤ 4 :=
    (Nat.add_le_add (Nat.le_refl _) hd).trans hnull.le
  omega

/-- A strictly negative discriminant excludes a real common-transversal plane. -/
theorem no_common {A B : Block} (hd : disc A B < 0) (P : Submodule ℝ V) :
    ¬ Common P A B := by
  intro h
  obtain ⟨x, hx, hne, _⟩ := h.axis₁
  exact hne (eq_zero_of_rank hd (h.rank hx))

end Boundary.Transversal

namespace Boundary

open Matrix Filter Topology
open Affine Transversal
open Reach (Columns Leaf)

/-- The two graph charts. No sign assumption is imposed on their discriminant. -/
structure Pivots (E : Columns) (u v : Leaf) : Prop where
  h3 : (left (project E e₄) (project E e₅)).det ≠ 0
  h4 : (left (project E u) (project E v)).det ≠ 0

/-- Four projected vectors in the free coordinates. -/
def projectedLeaves (E : Columns) (u v : Leaf) (x : Fin 4 → ℝ) : Fin 4 → V :=
  ![![1, x 0, 0, 0], ![0, 0, 1, x 1],
    project E (e₄ + x 2 • e₅), project E (u + x 3 • v)]

/-- The row relations obtained by eliminating the two lower pivot rows.
The coefficients include the central coordinates of the external leaves. -/
def FourLeafRows (u v : Leaf) (y : Coord) : Prop :=
  ∃ a b x : Fin 4 → ℝ, ∀ i : Fin 4,
    a i • topRow y 0 + b i • topRow y 1 = projectedLeaves (bottomExt y) u v x i

section Span

variable {u v : Leaf} {y : Coord}

private theorem graph_meets {x z : V} {r : ℝ} {P : Submodule ℝ V}
    (hdet : (left x z).det ≠ 0) (hp : x + r • z ∈ P) :
    Meets P (residualMap (graph x z)) := by
  refine ⟨_, hp, ?_, ?_⟩
  · intro h
    have h₀ : x 0 + r * z 0 = 0 := congrFun h 0
    have h₁ : x 1 + r * z 1 = 0 := congrFun h 1
    apply hdet
    rw [Matrix.det_fin_two]
    change x 0 * z 1 - z 0 * x 1 = 0
    linear_combination z 1 * h₀ - z 0 * h₁
  · have hx : residualMap (graph x z) x = 0 := (graph_contains hdet).1
    have hz : residualMap (graph x z) z = 0 := (graph_contains hdet).2
    rw [map_add, map_smul, hx, hz, smul_zero, add_zero]

/-- The first two leaves span independent coordinate directions even if the
remaining two leaf images specialize. -/
private theorem span_dimension {E : Columns} {x : Fin 4 → ℝ} {M : Mat 2 4 ℝ}
    (h : ∀ i, projectedLeaves E u v x i ∈ Submodule.span ℝ (Set.range M.row)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = 2 := by
  let N : Mat 2 4 ℝ := Matrix.of ![projectedLeaves E u v x 0, projectedLeaves E u v x 1]
  have hle : Submodule.span ℝ (Set.range N.row) ≤ Submodule.span ℝ (Set.range M.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h 0
    · exact h 1
  have hdet : (N.submatrix id ![0, 2]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change (1 : ℝ) * 1 - 0 * 0 ≠ 0
    norm_num
  have hlow := (N.rank_submatrix_le id ![0, 2])
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hlow
  have hmono := Submodule.finrank_mono hle
  rw [Matrix.finrank_span_range_row] at hmono
  exact le_antisymm (by rw [Matrix.finrank_span_range_row]; exact M.rank_le_height)
    (hlow.trans hmono)

/-- The two upper rows generate a genuine transversal on the graph domain.
No real-incidence assertion is made after taking Zariski closure. -/
theorem FourLeafRows.common (h : FourLeafRows u v y)
    (hp : Pivots (bottomExt y) u v) :
    Common (Submodule.span ℝ (Set.range (topRow y)))
      (third (bottomExt y)) (fourth (bottomExt y) u v) := by
  obtain ⟨a, b, x, heq⟩ := h
  let P := Submodule.span ℝ (Set.range (topRow y))
  have hm (i : Fin 2) : topRow y i ∈ P := Submodule.subset_span ⟨i, rfl⟩
  have hl (i) : projectedLeaves (bottomExt y) u v x i ∈ P := by
    rw [← heq i]
    exact P.add_mem (P.smul_mem _ (hm 0)) (P.smul_mem _ (hm 1))
  refine ⟨span_dimension (E := bottomExt y) (x := x) (u := u) (v := v)
    (M := Matrix.of (topRow y)) hl, ?_, ?_, ?_, ?_⟩
  · refine ⟨_, hl 0, ?_, ?_⟩
    · intro hz
      exact one_ne_zero (show (1 : ℝ) = 0 from congrFun hz 0)
    · funext j
      fin_cases j <;> rfl
  · refine ⟨_, hl 1, ?_, ?_⟩
    · intro hz
      exact one_ne_zero (show (1 : ℝ) = 0 from congrFun hz 2)
    · funext j
      fin_cases j <;> rfl
  · have h₂ : project (bottomExt y) (e₄ + x 2 • e₅) ∈ P := hl 2
    rw [project_add, project_smul] at h₂
    exact graph_meets hp.h3 h₂
  · have h₃ : project (bottomExt y) (u + x 3 • v) ∈ P := hl 3
    rw [project_add, project_smul] at h₃
    exact graph_meets hp.h4 h₃

theorem FourLeafRows.equations (h : FourLeafRows u v y)
    (hp : Pivots (bottomExt y) u v) : rowEquations u v y :=
  fun i => minors_of_rank ((h.common hp).rank (x := topRow y i) (Submodule.subset_span ⟨i, rfl⟩))

end Span

section Transfer

open MvPolynomial

/-- A numerator times an equation detecting the complement of a rational
chart vanishes on the whole generating set, including the exceptional points. -/
theorem transfer_nonzero_chart {ι : Type} {T : Set (Point ι)}
    {f g : Point ι → ℝ} {z : Point ι} (hg : RatOn Set.univ g)
    (hf : RatOn {y | g y ≠ 0} f) (hT : ∀ y ∈ T, g y ≠ 0 → f y = 0)
    (hz : cx z ∈ zeroLocus ℂ (equations T)) (hn : g z ≠ 0) : f z = 0 := by
  obtain ⟨a, ha⟩ := hg.zero_equation
  obtain ⟨b, hb⟩ := hf.zero_equation
  have hab : a * b ∈ equations T := by
    apply mem_equations.mpr
    intro y hy
    rw [map_mul]
    by_cases h : g y = 0
    · rw [(ha y trivial).mpr h, zero_mul]
    · rw [(hb y h).mpr (hT y hy h), mul_zero]
  have hzero : eval (cx z) (a * b) = 0 := hz (a * b) hab
  rw [map_mul] at hzero
  exact (hb z hn).mp ((mul_eq_zero.mp hzero).resolve_left
    (fun h => hn ((ha z trivial).mp h)))

end Transfer

namespace QuotientEquation

/-- The pivot product is evaluated without inverses. -/
def gate (u v : Leaf) (y : Coord) : ℝ :=
  (left (project (bottomExt y) e₄) (project (bottomExt y) e₅)).det *
    (left (project (bottomExt y) u) (project (bottomExt y) v)).det

theorem gate_ne {u v : Leaf} {y : Coord} :
    gate u v y ≠ 0 ↔ Pivots (bottomExt y) u v := by
  rw [gate, mul_ne_zero_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.h3, h.h4⟩⟩

variable {S : Set Coord}

private theorem rat_project (v : Leaf) (i : Fin 4) :
    RatOn S (fun y => project (bottomExt y) v i) := by
  change RatOn S (fun y => v i.castSucc.castSucc -
    bottomExt y (i.castAdd 2) 0 * v 4 - bottomExt y (i.castAdd 2) 1 * v 5)
  simp only [bottomExt_free, bottom]
  exact ((RatOn.const (S := S) (v i.castSucc.castSucc)).sub
    ((RatOn.coord ((0 : Fin 2).succ.succ, i)).mul (RatOn.const (v 4)))).sub
    ((RatOn.coord ((1 : Fin 2).succ.succ, i)).mul (RatOn.const (v 5)))

private theorem rat_left (u v : Leaf) (i j : Fin 2) :
    RatOn S (fun y => left (project (bottomExt y) u) (project (bottomExt y) v) i j) := by
  fin_cases i <;> fin_cases j
  · exact rat_project u 0
  · exact rat_project v 0
  · exact rat_project u 1
  · exact rat_project v 1

private theorem rat_right (u v : Leaf) (i j : Fin 2) :
    RatOn S (fun y => right (project (bottomExt y) u) (project (bottomExt y) v) i j) := by
  fin_cases i <;> fin_cases j
  · exact rat_project u 2
  · exact rat_project v 2
  · exact rat_project u 3
  · exact rat_project v 3

private theorem rat_pivot (u v : Leaf) :
    RatOn S (fun y => (left (project (bottomExt y) u) (project (bottomExt y) v)).det) :=
  RatOn.matrix_det (A := fun y => left (project (bottomExt y) u) (project (bottomExt y) v))
    (rat_left u v)

theorem rat_gate (u v : Leaf) : RatOn Set.univ (gate u v) :=
  (rat_pivot (S := Set.univ) e₄ e₅).mul (rat_pivot u v)

private theorem rat_graph (u v : Leaf)
    (h : ∀ y ∈ S, (left (project (bottomExt y) u) (project (bottomExt y) v)).det ≠ 0)
    (i j : Fin 2) :
    RatOn S (fun y => graph (project (bottomExt y) u) (project (bottomExt y) v) i j) :=
  RatOn.matrix_mul
    (A := fun y => right (project (bottomExt y) u) (project (bottomExt y) v))
    (B := fun y => (left (project (bottomExt y) u) (project (bottomExt y) v))⁻¹)
    (rat_right u v)
    (RatOn.matrix_inv (A := fun y => left (project (bottomExt y) u) (project (bottomExt y) v))
      (rat_left u v) h) i j

private theorem rat_top (i : Fin 2) (j : Fin 4) :
    RatOn S (fun y => topRow y i j) := RatOn.coord (i.castAdd 2, j)

private theorem rat_residual {A : Coord → Block}
    (h : ∀ i j, RatOn S (fun y => A y i j)) (r : Fin 2) (i : Fin 2) :
    RatOn S (fun y => residual (A y) (topRow y r) i) := by
  fin_cases i
  · exact (rat_top r 2).sub (((h 0 0).mul (rat_top r 0)).add ((h 0 1).mul (rat_top r 1)))
  · exact (rat_top r 3).sub (((h 1 0).mul (rat_top r 0)).add ((h 1 1).mul (rat_top r 1)))

private theorem rat_graphRow {A : Coord → Block}
    (h : ∀ i j, RatOn S (fun y => A y i j)) (r : Fin 2) (i : Fin 4) :
    RatOn S (fun y => graphRow (A y) (topRow y r) i) := by
  have hu := rat_residual (A := A) h r 0
  have hv := rat_residual (A := A) h r 1
  fin_cases i
  · exact (hv.mul (h 0 0)).sub (hu.mul (h 1 0))
  · exact (hv.mul (h 0 1)).sub (hu.mul (h 1 1))
  · exact hv.neg
  · exact hu

def systemAt (u v : Leaf) (r : Fin 2) (y : Coord) : Chart :=
  system (third (bottomExt y)) (fourth (bottomExt y) u v) (topRow y r)

private theorem rat_system (u v : Leaf) (r : Fin 2) (i j : Fin 4) :
    RatOn {y | gate u v y ≠ 0} (fun y => systemAt u v r y i j) := by
  fin_cases i
  · fin_cases j
    · exact (rat_top r 1).neg
    · exact rat_top r 0
    · exact RatOn.const 0
    · exact RatOn.const 0
  · fin_cases j
    · exact RatOn.const 0
    · exact RatOn.const 0
    · exact (rat_top r 3).neg
    · exact rat_top r 2
  · exact rat_graphRow (A := fun y => third (bottomExt y))
      (rat_graph (S := {y | gate u v y ≠ 0}) e₄ e₅
        (fun y hy => ((gate_ne (u := u) (v := v) (y := y)).mp hy).h3)) r j
  · exact rat_graphRow (A := fun y => fourth (bottomExt y) u v)
      (rat_graph (S := {y | gate u v y ≠ 0}) u v
        (fun y hy => ((gate_ne (u := u) (v := v) (y := y)).mp hy).h4)) r j

theorem rat_minor (u v : Leaf) (r : Fin 2) (i j : Fin 3 → Fin 4) :
    RatOn {y | gate u v y ≠ 0} (fun y => ((systemAt u v r y).submatrix i j).det) :=
  RatOn.matrix_det (A := fun y => (systemAt u v r y).submatrix i j)
    (fun a b => rat_system u v r (i a) (j b))

end QuotientEquation

open QuotientEquation

variable {T : Set Coord} {Q : Variety Idx} {p : Coord} {u v : Leaf}

/-- Neither a complex lift nor a real completion is assumed on the limiting locus. -/
theorem rowEquations_of_vanishing
    (hT : ∀ y ∈ T, Pivots (bottomExt y) u v → rowEquations u v y)
    (hp : cx p ∈ MvPolynomial.zeroLocus ℂ (equations T)) (hg : Pivots (bottomExt p) u v) :
    rowEquations u v p := by
  intro r i j
  exact transfer_nonzero_chart (T := T) (z := p) (rat_gate u v) (rat_minor u v r i j)
    (fun y hy hn => hT y hy (gate_ne.mp hn) r i j) hp (gate_ne.mpr hg)

theorem rowEquations_of_closure
    (hQ : equations T ≤ Q.asIdeal)
    (hT : ∀ y ∈ T, Pivots (bottomExt y) u v → rowEquations u v y)
    (hp : p ∈ realLocus Q) (hg : Pivots (bottomExt p) u v) :
    rowEquations u v p :=
  rowEquations_of_vanishing hT (fun f hf => mem_realLocus.mp hp f (hQ hf)) hg

/-- Local formulation appropriate to the relative-interior argument. -/
theorem eventually_rowEquations (hQ : Q.asIdeal = equations T)
    (hT : ∀ y ∈ T, Pivots (bottomExt y) u v → rowEquations u v y)
    (hv : Valid (bottomExt p) u v) :
    ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → rowEquations u v y := by
  have hvalid : ∀ᶠ y in 𝓝 p, Valid (bottomExt y) u v :=
    Valid.eventually (p := p) (E := bottomExt) (u := fun _ => u) (v := fun _ => v) hv
      continuous_bottomExt.continuousAt continuousAt_const continuousAt_const
  exact hvalid.mono fun _ hy h => rowEquations_of_closure hQ.ge hT h ⟨hy.h3, hy.h4⟩

/-- Starting from four explicit row equations on a generating patch, extend
all cubic rank conditions to the full real locus near any valid point. -/
theorem eventually_rowEquations_of_fourLeafRows (hQ : Q.asIdeal = equations T)
    (hT : ∀ y ∈ T, FourLeafRows u v y) (hv : Valid (bottomExt p) u v) :
    ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → rowEquations u v y :=
  eventually_rowEquations hQ (fun y hy => (hT y hy).equations) hv

theorem eventually_central_of_fourLeafRows (hQ : Q.asIdeal = equations T)
    (hT : ∀ y ∈ T, FourLeafRows u v y) (hv : Valid (bottomExt p) u v) :
    ∀ᶠ y in 𝓝 p, y ∈ realLocus Q → central y :=
  eventually_central_of_rowEquations hv (eventually_rowEquations_of_fourLeafRows hQ hT hv)

end Boundary
