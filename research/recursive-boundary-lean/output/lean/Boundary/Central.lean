import Boundary.Chart
import Boundary.Reach
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Central coordinates, continuation and the open data

The same central chart can be used at two different points. An open sheet
of central points at a first plane makes the whole affine central space
belong to the algebraic component. The negative discriminant is then tested
at the second plane. Algebraic continuation gives no membership of a real
region, which must still be established via its actual boundary.
-/

noncomputable section

namespace Boundary

open Filter Topology Affine

variable {Q : Variety Idx}

/-- The plane with the two central pivots and normalized lower free rows `g`. -/
def centralGraph (g : Reach.Graph) : Coord :=
  centralPoint ![g 0, g 1, g 2, g 3, ![1, 0], ![0, 1]]

theorem centralGraph_apply (g : Reach.Graph) (i j : Fin 4) :
    centralGraph g (i, j) = (![0, 0, g j 0, g j 1] : Fin 4 → ℝ) i := by
  fin_cases j <;> rfl

@[simp] theorem central_centralGraph (g : Reach.Graph) : central (centralGraph g) :=
  central_centralPoint _

@[simp] theorem bottom_centralGraph (g : Reach.Graph) : bottom (centralGraph g) = g := by
  funext j a
  unfold bottom
  rw [centralGraph_apply]
  fin_cases a <;> rfl

theorem centralGraph_bottom {y : Coord} (hy : central y) : centralGraph (bottom y) = y :=
  centralPoint_bottomExt hy

theorem continuous_centralGraph : Continuous centralGraph := by
  apply continuous_pi
  rintro ⟨i, j⟩
  simp_rw [centralGraph_apply]
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply 0).comp (continuous_apply j)
  · exact (continuous_apply 1).comp (continuous_apply j)

/-- The locus of central planes is a copy of the full eight-coordinate
space with its ordinary product topology. -/
def centralHomeomorph : Reach.Graph ≃ₜ {y : Coord // central y} where
  toFun g := ⟨centralGraph g, central_centralGraph g⟩
  invFun y := bottom y.1
  left_inv g := bottom_centralGraph g
  right_inv y := Subtype.ext (centralGraph_bottom y.2)
  continuous_toFun := continuous_centralGraph.subtype_mk _
  continuous_invFun := continuous_bottom.comp continuous_subtypeVal

/-- Flatten graph entries with the same convention as `bottomEight`. -/
def graphHomeomorph : Reach.Graph ≃ₜ (Fin 8 → ℝ) where
  toFun g k :=
    let ij := (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8).symm k
    g ij.2 ij.1
  invFun v j i := v (finProdFinEquiv (i, j))
  left_inv g := by
    funext j i
    exact congrArg (fun ij : Fin 2 × Fin 4 ↦ g ij.2 ij.1) (finProdFinEquiv.symm_apply_apply (i, j))
  right_inv v := by
    funext k
    exact congrArg v ((finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8).apply_symm_apply k)
  continuous_toFun := continuous_pi fun k ↦
    let ij := (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8).symm k
    (continuous_apply ij.1).comp (continuous_apply ij.2)
  continuous_invFun := continuous_pi fun j ↦ continuous_pi fun i ↦
    continuous_apply (finProdFinEquiv (i, j))

def centralEight : {y : Coord // central y} ≃ₜ (Fin 8 → ℝ) :=
  centralHomeomorph.symm.trans graphHomeomorph

theorem centralEight_apply (y : {y : Coord // central y}) :
    centralEight y = bottomEight y.1 := rfl

/-- Lift the eight entries back to the plane containing the central pair. -/
def liftEight (w : Fin 8 → ℝ) : Coord := (centralEight.symm w).1

theorem continuous_liftEight : Continuous liftEight :=
  continuous_subtypeVal.comp centralEight.symm.continuous

theorem liftEight_bottomEight {y : Coord} (h : central y) : liftEight (bottomEight y) = y :=
  congrArg Subtype.val (centralEight.symm_apply_apply ⟨y, h⟩)

theorem bottomEight_liftEight (w : Fin 8 → ℝ) : bottomEight (liftEight w) = w :=
  centralEight.apply_symm_apply w

/-- On an actual patch of coincidence with the central locus the projection
is a homeomorphism, including continuity of the inverse into the patch. -/
def eightPatchHomeomorph {W U : Set Coord} (h : ∀ y ∈ U, y ∈ W ↔ central y) :
    (W ∩ U : Set Coord) ≃ₜ (liftEight ⁻¹' U) where
  toFun y := ⟨bottomEight y.1, by
    change liftEight (bottomEight y.1) ∈ U
    rw [liftEight_bottomEight ((h _ y.2.2).mp y.2.1)]
    exact y.2.2⟩
  invFun w := ⟨liftEight w.1, ⟨(h _ w.2).mpr (centralEight.symm w.1).2, w.2⟩⟩
  left_inv y := Subtype.ext (liftEight_bottomEight ((h _ y.2.2).mp y.2.1))
  right_inv w := Subtype.ext (bottomEight_liftEight w.1)
  continuous_toFun := (continuous_bottomEight.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_liftEight.comp continuous_subtypeVal).subtype_mk _

theorem exists_eight_patch {W : Set Coord} {p : Coord} (hp : central p)
    (h : ∀ᶠ y in 𝓝 p, y ∈ W ↔ central y) :
    ∃ U : Set Coord, IsOpen U ∧ p ∈ U ∧
      ∃ V : Set (Fin 8 → ℝ), IsOpen V ∧ V.Nonempty ∧
        Nonempty ((W ∩ U : Set Coord) ≃ₜ V) := by
  obtain ⟨U, hU, ho, hpu⟩ := eventually_nhds_iff.mp h
  refine ⟨U, ho, hpu, liftEight ⁻¹' U, ho.preimage continuous_liftEight,
    ⟨bottomEight p, ?_⟩, ⟨eightPatchHomeomorph hU⟩⟩
  change liftEight (bottomEight p) ∈ U
  rwa [liftEight_bottomEight hp]

/-- Complex-valued coordinate functions of the real linear central chart. -/
private def centralEmbedding : Reach.Graph →ₗ[ℝ] Idx → ℂ where
  toFun g := cx (centralGraph g)
  map_add' a b := by
    funext ij
    obtain ⟨i, j⟩ := ij
    fin_cases i <;> simp [cx, centralGraph_apply]
  map_smul' r a := by
    funext ij
    obtain ⟨i, j⟩ := ij
    fin_cases i <;> simp [cx, centralGraph_apply, Complex.real_smul]

/-- The complex polynomials defining Q vanish throughout the central
chart if they vanish on a nonempty real open subset of it. -/
theorem centralGraph_mem_of_eventually {g : Reach.Graph}
    (h : ∀ᶠ t in 𝓝 g, centralGraph t ∈ realLocus Q) (w : Reach.Graph) :
    centralGraph w ∈ realLocus Q := by
  apply mem_realLocus.mpr
  intro f hf
  have ha := AnalyticOnNhd.eval_linearMap centralEmbedding f
  have he : (fun t ↦ MvPolynomial.eval (centralEmbedding t) f) = (fun _ ↦ (0 : ℂ)) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := g)
      (h.mono fun _ ht ↦ mem_realLocus.mp ht f hf)
  exact congrFun he w

/-- Ambient-neighborhood version of the central continuation argument. -/
theorem central_mem_of_local {x : Coord} (hx : central x)
    (h : ∀ᶠ y in 𝓝 x, central y → y ∈ realLocus Q) {y : Coord} (hy : central y) :
    y ∈ realLocus Q := by
  have hc := continuous_centralGraph.tendsto (bottom x)
  rw [centralGraph_bottom hx] at hc
  have hg : ∀ᶠ t in 𝓝 (bottom x), centralGraph t ∈ realLocus Q :=
    (hc.eventually h).mono fun t ht ↦ ht (central_centralGraph t)
  rw [← centralGraph_bottom hy]
  exact centralGraph_mem_of_eventually hg _

end Boundary
