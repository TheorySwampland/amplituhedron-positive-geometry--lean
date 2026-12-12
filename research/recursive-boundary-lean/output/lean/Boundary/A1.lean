import Boundary.Global
import Boundary.OrderedSigns

/-!
# The real-region conditions of Appendix A.1 and propagation by P1

All operations below have fixed ambient coordinates. Relative interiors and
closures are taken in the subtype topology of the entire real locus.
Semialgebraic conditions use the increasing Plücker labels and a common
nonzero scalar. The model of a topological chart is Euclidean space.
The conditions in this file retain no orientation or rational forms.
-/

noncomputable section

namespace Boundary.ABL

open Boundary.Affine Pivot Pivot.Plucker Set

/-- Embed the result of a genuine subspace interior back into real planes. -/
def inside (A S : Set Plane) : Set Plane :=
  (Subtype.val : A → Plane) '' interior ((Subtype.val : A → Plane) ⁻¹' S)

/-- First take interior and then closure, both in the real subspace. -/
def regularize (A S : Set Plane) : Set Plane :=
  (Subtype.val : A → Plane) '' closure (interior ((Subtype.val : A → Plane) ⁻¹' S))

def real (X : Cone) := realPart 1 X.val

def boundarySet (X : Cone) (S : Set Plane) : Set Plane := S \ inside (real X) S

/-- All real frame representatives of the actual boundary, then complex
homogeneous Zariski closure. Rank-deficient frames cannot be representatives
of an element of Plane. -/
def algebraicSet (X : Cone) (S : Set Plane) : Set CFrame :=
  projClosure (toComplex '' {A | ∃ p ∈ boundarySet X S, rowSpace A = p.space})

def boundaryPiece (X : Cone) (S : Set Plane) (Y : Cone) : Set Plane :=
  regularize (real Y) (real Y ∩ boundarySet X S)

def child (X : Cone) (S : Set Plane) (Y : Cone) (n : ℕ) : Prop :=
  Y.val ⊆ algebraicSet X S ∧
  ProjectivePoint.points (algebraicSet X S) Y.val ∈
    irreducibleComponents (ProjectivePoint (algebraicSet X S)) ∧
  topologicalKrullDim (ProjectivePoint Y.val) = n

/-- Necessary conditions on one pair with an undirected topological atlas.
The global dimension, nonemptiness, closedness and density are retained. -/
structure Region (n : ℕ) (X : Cone) (S : Set Plane) : Prop where
  dimension : topologicalKrullDim (ProjectivePoint X.val) = n
  nonempty : S.Nonempty
  subset : S ⊆ real X
  closed : IsClosed S
  signs : OrderedSigns S
  closure_interior : regularize (real X) S = S
  atlas : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (inside (real X) S))

/-- The zero-dimensional clause includes the single point and the full real
region. Every positive-dimensional child must recursively satisfy the same
real requirements. This is only part of the definition in §2.1. -/
def Recursive : ℕ → Cone → Set Plane → Prop
  | 0, X, S => Region 0 X S ∧ Subsingleton (ProjectivePoint X.val) ∧ S = real X
  | n+1, X, S => Region (n+1) X S ∧
      ∀ Y, child X S Y n → Recursive n Y (boundaryPiece X S Y)

theorem inside_eq (A S : Set Plane) : inside A S = ri A S := by
  rw [inside,← ri_subtype]
  apply image_preimage_eq_of_subset
  rw [Subtype.range_val]
  exact fun _ h => h.1

theorem regularize_eq (A S : Set Plane) :
    regularize A S = A ∩ closure (ri A S) := by
  rw [regularize,← closure_ri_subtype]
  apply image_preimage_eq_of_subset
  rw [Subtype.range_val]
  exact inter_subset_left

theorem boundarySet_eq (X : Cone) (S : Set Plane) :
    boundarySet X S = realBoundary 1 X.val S := by
  rw [boundarySet,inside_eq]
  rfl

theorem algebraicSet_eq (X : Cone) (S : Set Plane) :
    algebraicSet X S = algebraicBoundary 1 X.val S := by
  rw [algebraicSet,boundarySet_eq,algebraicBoundary,ambientFrames]
  simp only [Matrix.mul_one]

theorem boundaryPiece_eq (X : Cone) (S : Set Plane) (Y : Cone) :
    boundaryPiece X S Y = subregion 1 X.val S Y.val := by
  rw [boundaryPiece,regularize_eq,boundarySet_eq]
  rfl

theorem child_iff (X : Cone) (S : Set Plane) (Y : Cone) (n : ℕ) :
    child X S Y n ↔ DivisorAt 1 n X S Y := by
  rw [child,algebraicSet_eq]
  exact ⟨fun h => ⟨⟨Y.property.1,h.1,h.2.1⟩,h.2.2⟩,
    fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩⟩

theorem Region.forget {n : ℕ} {X : Cone} {S : Set Plane}
    (h : Region n X S) : RegionAt 1 X.val S n := by
  have hc := h.closure_interior
  have ha := h.atlas
  rw [regularize_eq] at hc
  rw [inside_eq] at ha
  exact ⟨h.subset,h.closed,hc,atlas_of_euclidean ha,h.signs.projective⟩

theorem Recursive.forget {n : ℕ} {X : Cone} {S : Set Plane}
    (h : Recursive n X S) : GlobalRequired 1 n X S := by
  induction n generalizing X S with
  | zero => exact h.1.forget
  | succ n ih =>
    refine ⟨h.1.forget, ?_⟩
    intro Y hy
    have ht := h.2 Y ((child_iff X S Y n).mpr hy)
    rw [boundaryPiece_eq] at ht
    exact ih ht

end Boundary.ABL
