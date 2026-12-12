import Boundary.Inverse
import Boundary.Flatten
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Open domains for the row-family graph map

The source restrictions require only five nonvanishing determinants. The
target restrictions are those of the inverse system and the pivot of its
reconstruction. These sets are open for the Euclidean topology.
-/

noncomputable section

namespace Boundary.Pivot

open Matrix Set Filter Topology

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxHeartbeats 50000

section Openness

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ}

private theorem cont_inv (G : X → Mat n n ℝ) (hG : Continuous G)
    (x : X) (h : (G x).det ≠ 0) : ContinuousAt (fun z => (G z)⁻¹) x :=
  ContinuousAt.comp' (x := x) (f := G) (g := Inv.inv)
    (continuousAt_matrix_inv (G x) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h))
    hG.continuousAt

private theorem cont_inv_mul (G F : X → Mat n n ℝ) (hG : Continuous G) (hF : Continuous F)
    (x : X) (h : (G x).det ≠ 0) : ContinuousAt (fun z => (G z)⁻¹ * F z) x :=
  ContinuousAt.mul (f := fun z => (G z)⁻¹) (g := F) (cont_inv G hG x h) hF.continuousAt

private theorem cont_row_inv (b : X → Fin n → ℝ) (G : X → Mat n n ℝ)
    (hb : Continuous b) (hG : Continuous G)
    (x : X) (h : (G x).det ≠ 0) : ContinuousAt (fun z => b z ᵥ* (G z)⁻¹) x := by
  have hm : Continuous (fun p : (Fin n → ℝ) × Mat n n ℝ => p.1 ᵥ* p.2) :=
    continuous_fst.matrix_vecMul continuous_snd
  exact ContinuousAt.comp' (x := x) (f := fun z => (b z, (G z)⁻¹))
    (g := fun p : (Fin n → ℝ) × Mat n n ℝ => p.1 ᵥ* p.2)
    hm.continuousAt (hb.continuousAt.prodMk (cont_inv G hG x h))

private theorem isOpen_avoid {ι : Type} [Finite ι]
    (p : X → ℝ) (r : Y → ι → ℝ) (f : X → Y)
    (hp : Continuous p) (hr : ∀ i, Continuous (fun y => r y i))
    (hf : ∀ x, p x ≠ 0 → ContinuousAt f x) :
    IsOpen {x | p x ≠ 0 ∧ ∀ i, r (f x) i ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  change ∀ᶠ z in 𝓝 x, p z ≠ 0 ∧ ∀ i, r (f z) i ≠ 0
  refine (hp.continuousAt.eventually_ne h₁).and (eventually_all.mpr fun i => ?_)
  exact (ContinuousAt.comp' (f := f) (g := fun y => r y i) (x := x)
    (hr i).continuousAt (hf x h₁)).eventually_ne (h₂ i)

private theorem isOpen_avoid_inv {ι : Type} [Finite ι]
    (p : X → ℝ) (r : Y → ι → ℝ) (g : Y → X)
    (hp : Continuous p) (hr : ∀ i, Continuous (fun y => r y i))
    (hg : ∀ y, (∀ i, r y i ≠ 0) → ContinuousAt g y) :
    IsOpen {y | p (g y) ≠ 0 ∧ ∀ i, r y i ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨h₁,h₂⟩ := hy
  change ∀ᶠ z in 𝓝 y, p (g z) ≠ 0 ∧ ∀ i, r z i ≠ 0
  refine ((ContinuousAt.comp' (f := g) (g := p) (x := y)
    hp.continuousAt (hg y h₂)).eventually_ne h₁).and (eventually_all.mpr fun i => ?_)
  exact (hr i).continuousAt.eventually_ne (h₂ i)

end Openness

namespace Family

variable (A : Family)

theorem continuous_P : Continuous A.P := by
  change Continuous (fun u : Chart => fun i => A.bP i + u i ᵥ* A.LP i)
  exact continuous_pi fun i =>
    (continuous_const (y := A.bP i)).add
      (Continuous.matrix_vecMul (A := fun u : Chart => u i) (B := fun _ => A.LP i)
        (continuous_pi fun j => continuous_id.matrix_elem i j) continuous_const)

theorem continuous_F : Continuous A.F := by
  change Continuous (fun u : Chart => fun i => A.bF i + u i ᵥ* A.LF i)
  exact continuous_pi fun i =>
    (continuous_const (y := A.bF i)).add
      (Continuous.matrix_vecMul (A := fun u : Chart => u i) (B := fun _ => A.LF i)
        (continuous_pi fun j => continuous_id.matrix_elem i j) continuous_const)

theorem continuous_M (i : Fin 4) : Continuous (fun y => A.M y i) :=
  (continuous_const (y := A.LF i)).sub
    (Continuous.matrix_mul (A := fun _ : Chart => A.LP i) (B := id) continuous_const continuous_id)

theorem continuousAt_forward {u : Chart} (h : (A.P u).det ≠ 0) : ContinuousAt A.forward u :=
  cont_inv_mul A.P A.F A.continuous_P A.continuous_F u h

theorem continuousAt_inverse {y : Chart} (h : ∀ i, (A.M y i).det ≠ 0) :
    ContinuousAt A.inverse y := by
  change ContinuousAt (fun z : Chart => fun i =>
    (A.bP i ᵥ* z - A.bF i) ᵥ* (A.M z i)⁻¹) y
  exact continuousAt_pi' fun i =>
    cont_row_inv (fun z : Chart => A.bP i ᵥ* z - A.bF i) (fun z => A.M z i)
      ((Continuous.matrix_vecMul (A := fun _ : Chart => A.bP i) (B := id)
        continuous_const continuous_id).sub continuous_const)
      (A.continuous_M i) y (h i)

theorem isOpen_good : IsOpen {u | A.Good u} :=
  isOpen_avoid (fun u => (A.P u).det) (fun y i => (A.M y i).det) A.forward
    A.continuous_P.matrix_det (fun i => (A.continuous_M i).matrix_det)
    (fun u h => A.continuousAt_forward (u := u) h)

theorem isOpen_target : IsOpen {y | A.Target y} :=
  isOpen_avoid_inv (fun u => (A.P u).det) (fun y i => (A.M y i).det) A.inverse
    A.continuous_P.matrix_det (fun i => (A.continuous_M i).matrix_det)
    (fun y h => A.continuousAt_inverse (y := y) h)

/-- The graph map as a partial homeomorphism before flattening. -/
def graphEquiv : OpenPartialHomeomorph Chart Chart where
  toFun := A.forward
  invFun := A.inverse
  source := {u | A.Good u}
  target := {y | A.Target y}
  map_source' := fun u h => A.target_forward (u := u) h
  map_target' := fun y h => A.good_inverse (y := y) h
  left_inv' := fun u h => A.inverse_forward (u := u) h
  right_inv' := fun y h => A.forward_inverse (y := y) h
  continuousOn_toFun := fun u h => (A.continuousAt_forward (u := u)
    (show A.Good u from h).1).continuousWithinAt
  continuousOn_invFun := fun y h => (A.continuousAt_inverse (y := y)
    (show A.Target y from h).2).continuousWithinAt
  open_source := A.isOpen_good
  open_target := A.isOpen_target

/-- The same map in the coordinate space of the affine recursion. -/
def coordEquiv : OpenPartialHomeomorph Coord Coord :=
  flattenHomeomorph.symm.transOpenPartialHomeomorph
    (flattenHomeomorph.symm.transOpenPartialHomeomorph A.graphEquiv.symm).symm

@[simp] theorem coordEquiv_apply (v : Coord) :
    A.coordEquiv v = flatten (A.forward (unflatten v)) := rfl

@[simp] theorem coordEquiv_symm_apply (y : Coord) :
    A.coordEquiv.symm y = flatten (A.inverse (unflatten y)) := rfl

@[simp] theorem mem_coordEquiv_source (v : Coord) :
    v ∈ A.coordEquiv.source ↔ A.Good (unflatten v) := Iff.rfl

@[simp] theorem mem_coordEquiv_target (y : Coord) :
    y ∈ A.coordEquiv.target ↔ A.Target (unflatten y) := Iff.rfl

end Family
end Boundary.Pivot
