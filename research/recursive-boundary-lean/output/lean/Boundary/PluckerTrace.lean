import Boundary.PivotTest
import Boundary.Chart
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Restricting complex projective equations to the pivot chart

Use the full alternating list of four-row Plücker coordinates. Repeated
columns give zero and permuting the four labels has the usual sign. A chart
coordinate on a graph is the minor obtained by replacing one pivot column.
Multiplication by an additional copy of the pivot minor allows an equation
on this chart to extend by zero on its complement.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix MvPolynomial Set

attribute [local irreducible] Matrix.det Matrix.inv

abbrev Label := Fin 4 → Fin 8
abbrev CFrame := Mat 4 8 ℂ
abbrev CPoint := Idx → ℂ

variable {K : Type} [CommRing K]

def delta (Y : Mat 4 8 K) (I : Label) : K := (Y.submatrix id I).det

def graph (x : Idx → K) : Mat 4 8 K := Matrix.of fun i =>
  ![(1 : Mat 4 4 K) i 0, (1 : Mat 4 4 K) i 1, x (i, 0), x (i, 1), x (i, 2), x (i, 3),
    (1 : Mat 4 4 K) i 2, (1 : Mat 4 4 K) i 3]

theorem graph_piv (x : Idx → K) : (graph x).submatrix id pcols = 1 := by
  ext i j
  fin_cases j <;> rfl

theorem graph_free (x : Idx → K) : (graph x).submatrix id fcols =
    Matrix.of (fun i j => x (i,j)) := by
  ext i j
  fin_cases j <;> rfl

theorem delta_piv (x : Idx → K) : delta (graph x) pcols = 1 := by
  rw [delta, graph_piv, Matrix.det_one]

def replacement (ij : Idx) : Label := Function.update pcols ij.1 (fcols ij.2)

theorem delta_replacement (x : Idx → K) (ij : Idx) :
    delta (graph x) (replacement ij) = x ij := by
  obtain ⟨i, j⟩ := ij
  let u : Fin 4 → K := fun k => x (k,j)
  have he : (graph x).submatrix id (replacement (i,j)) =
      (1 : Mat 4 4 K).updateCol i u := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq, replacement, Function.update_apply, Matrix.updateCol_apply]
    by_cases h : b = i
    · simp only [ite_eq_left h]
      exact congrArg (fun T : Mat 4 4 K => T a j) (graph_free x)
    · simp only [ite_eq_right h]
      exact congrArg (fun T : Mat 4 4 K => T a b) (graph_piv x)
  rw [delta, he, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

/-- A homogeneous representative of an arbitrary polynomial on the graph.
The degree is allowed to grow under addition to avoid total-degree bounds. -/
theorem homogeneous_extension (p : MvPolynomial Idx ℂ) :
    ∃ d : ℕ, ∃ F : MvPolynomial Label ℂ, F.IsHomogeneous d ∧
      ∀ x : CPoint, eval (delta (graph x)) F = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, C a, isHomogeneous_C _ _, fun x => by simp only [eval_C]⟩
  | add p q hp hq =>
    obtain ⟨d, F, hf, ef⟩ := hp
    obtain ⟨e, G, hg, eg⟩ := hq
    refine ⟨d + e, F * X pcols ^ e + X pcols ^ d * G,
      (hf.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul hg), ?_⟩
    intro x
    simp only [map_add, map_mul, map_pow, eval_X, delta_piv, one_pow, mul_one, one_mul, ef, eg]
  | mul_X p ij hp =>
    obtain ⟨d, F, hf, ef⟩ := hp
    refine ⟨d + 1, F * X (replacement ij), hf.mul (isHomogeneous_X _ _), ?_⟩
    intro x
    rw [map_mul, map_mul, ef, eval_X, eval_X, delta_replacement]

theorem delta_mul_left (U : Mat 4 4 ℂ) (Y : CFrame) :
    delta (U * Y) = U.det • delta Y := by
  funext I
  exact Matrix.det_mul U (Y.submatrix id I)

/-- The homogeneous preimage of the complex Zariski closure in the
Plücker embedding, tested on frame representatives. -/
def projClosure (S : Set CFrame) : Set CFrame :=
  {Y | ∀ d : ℕ, ∀ F : MvPolynomial Label ℂ, F.IsHomogeneous d →
    (∀ W ∈ S, eval (delta W) F = 0) → eval (delta Y) F = 0}

/-- The affine chart meets the same projected row spaces. -/
def graphTrace (S : Set CFrame) : Set CPoint :=
  {x | ∃ U : Mat 4 4 ℂ, U.det ≠ 0 ∧ U * graph x ∈ S}

/-- Every frame whose pivot is nonzero admits the graph presentation used
in `graphTrace`. -/
theorem exists_graph (Y : CFrame) (h : delta Y pcols ≠ 0) :
    ∃ x : CPoint, Y = (Y.submatrix id pcols) * graph x := by
  let P := Y.submatrix id pcols
  let F := Y.submatrix id fcols
  let A := P⁻¹ * F
  let x : CPoint := fun ij => A ij.1 ij.2
  have hp : P.det ≠ 0 := h
  have hp' : P * (graph x).submatrix id pcols = P := by
    rw [graph_piv, Matrix.mul_one]
  have hf' : P * (graph x).submatrix id fcols = F := by
    rw [graph_free]
    exact Matrix.mul_nonsing_inv_cancel_left P F (isUnit_iff_ne_zero.mpr hp)
  refine ⟨x, ?_⟩
  ext i j
  obtain ⟨j, rfl⟩ := pivotOrder.surjective j
  refine Fin.addCases (m := 4) (n := 4) (fun k => ?_) (fun k => ?_) j
  · rw [pivotOrder_piv]
    exact congrArg (fun C : Mat 4 4 ℂ => C i k) hp'.symm
  · rw [pivotOrder_free]
    exact congrArg (fun C : Mat 4 4 ℂ => C i k) hf'.symm

/-- Minors of graph representatives are ordinary affine polynomials. -/
def graphPoly (I : Label) : MvPolynomial Idx ℂ :=
  delta (graph (X : Idx → MvPolynomial Idx ℂ)) I

theorem eval_graphPoly (x : CPoint) (I : Label) :
    eval x (graphPoly I) = delta (graph x) I := by
  have he : (graph (X : Idx → MvPolynomial Idx ℂ)).map (eval x) = graph x := by
    ext i j
    fin_cases j <;> simp [graph, Matrix.one_apply, apply_ite (eval x)]
  rw [graphPoly, delta, RingHom.map_det_submatrix, he, delta]

theorem eval_graph_pullback (F : MvPolynomial Label ℂ) (x : CPoint) :
    eval x (aeval graphPoly F) = eval (delta (graph x)) F := by
  have he : (fun i => aeval x (graphPoly i)) = delta (graph x) :=
    funext (eval_graphPoly x)
  exact (comp_aeval_apply graphPoly (aeval x) F).trans (congrArg (fun v => aeval v F) he)

theorem graph_preimage_projClosure (S : Set CFrame) :
    graph ⁻¹' projClosure S = zeroLocus ℂ (vanishingIdeal ℂ (graphTrace S)) := by
  ext x
  constructor
  · intro hx p hp
    obtain ⟨d, F, hf, hF⟩ := homogeneous_extension p
    have hQ : ∀ W ∈ S, eval (delta W) (X pcols * F) = 0 := by
      intro W hW
      rw [map_mul, eval_X]
      by_cases h : delta W pcols = 0
      · rw [h, zero_mul]
      obtain ⟨y, hy⟩ := exists_graph W h
      have hz : eval y p = 0 := hp y ⟨W.submatrix id pcols, h, by rw [← hy]; exact hW⟩
      have he : eval (delta W) F = 0 := by
        rw [hy, delta_mul_left, hf.eval_smul, hF, hz, mul_zero]
      rw [he, mul_zero]
    have ht := hx (1 + d) _ ((isHomogeneous_X ℂ pcols).mul hf) hQ
    rw [map_mul, eval_X, delta_piv, one_mul, hF] at ht
    exact ht
  · intro hx d F hf hF
    have hQ : aeval graphPoly F ∈ vanishingIdeal ℂ (graphTrace S) := by
      rintro y ⟨U, hu, hY⟩
      have ht := hF _ hY
      rw [delta_mul_left, hf.eval_smul] at ht
      rw [show aeval y (aeval graphPoly F) = eval (delta (graph y)) F from
        eval_graph_pullback F y]
      exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hu)
    rw [← eval_graph_pullback]
    exact hx _ hQ

/-! ## Real inputs and complex equations -/

def toComplex (Y : Frame) : CFrame := Y.map Complex.ofRealHom

def traceReal (S : Set Frame) : Set Coord :=
  {x | ∃ Y ∈ S, (piv Y).det ≠ 0 ∧ (fun ij : Idx => coord Y ij.1 ij.2) = x}

theorem complex_graph (y : Chart) :
    toComplex (lift y) = graph (Affine.cx (fun ij : Idx => y ij.1 ij.2)) := by
  have hid (i k : Fin 4) : Complex.ofRealHom ((1 : Chart) i k) = (1 : Mat 4 4 ℂ) i k := by
    rw [Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  ext i j
  fin_cases j
  · exact hid i 0
  · exact hid i 1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hid i 2
  · exact hid i 3

theorem toComplex_factor (Y : Frame) (h : (piv Y).det ≠ 0) :
    toComplex Y = (piv Y).map Complex.ofRealHom *
      graph (Affine.cx (fun ij : Idx => coord Y ij.1 ij.2)) := by
  rw [← complex_graph]
  exact ((congrArg toComplex (mul_lift_coord Y h)).symm).trans Matrix.map_mul

theorem graphTrace_complex (S : Set Frame) :
    graphTrace (toComplex '' S) = Affine.cx '' traceReal S := by
  ext x
  constructor
  · rintro ⟨U, hu, Y, hY, he⟩
    have hU : U.det = Complex.ofRealHom (piv Y).det := by
      have ht : delta (U * graph x) pcols = delta (toComplex Y) pcols :=
        congrArg (fun A => delta A pcols) he.symm
      rw [delta_mul_left, Pi.smul_apply, smul_eq_mul, delta_piv, mul_one] at ht
      exact ht.trans (Complex.ofRealHom.map_det (piv Y)).symm
    have hp : (piv Y).det ≠ 0 := by
      intro hz
      exact hu (hU.trans ((congrArg Complex.ofRealHom hz).trans (map_zero _)))
    let y : Coord := fun ij => coord Y ij.1 ij.2
    refine ⟨y, ⟨Y, hY, hp, rfl⟩, ?_⟩
    have ht : (piv Y).map Complex.ofRealHom * graph (Affine.cx y) = U * graph x :=
      (toComplex_factor Y hp).symm.trans he
    have hd : ((piv Y).map Complex.ofRealHom).det = U.det :=
      (Complex.ofRealHom.map_det (piv Y)).symm.trans hU.symm
    funext ij
    have hl := congrFun (congrArg delta ht) (replacement ij)
    rw [delta_mul_left, delta_mul_left, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      delta_replacement, delta_replacement, hd] at hl
    exact mul_left_cancel₀ hu hl
  · rintro ⟨x, ⟨Y, hY, hp, rfl⟩, rfl⟩
    refine ⟨(piv Y).map Complex.ofRealHom, ?_, Y, hY, toComplex_factor Y hp⟩
    intro hh
    exact (Complex.ofReal_ne_zero.mpr hp) ((Complex.ofRealHom.map_det (piv Y)).trans hh)

/-- The chart trace of the projective complex closure of any real family
of frames equals the affine complex closure computed by A.1 in this chart. -/
theorem projective_affine_trace (S : Set Frame) :
    graph ⁻¹' projClosure (toComplex '' S) = zeroLocus ℂ (Affine.equations (traceReal S)) := by
  rw [graph_preimage_projClosure, graphTrace_complex, Affine.equations]

end Boundary.Pivot.Plucker
