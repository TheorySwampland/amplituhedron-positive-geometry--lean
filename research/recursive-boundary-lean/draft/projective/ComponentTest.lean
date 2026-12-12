import Boundary.Restriction
import Boundary.HomogeneousPoint

/-!
# Direct formulation with Mathlib's irreducible components

The child locus is a closed cone in frame coordinates. The test for
being a component is made on the corresponding nonzero projective points,
identified by their homogeneous equations. Only the real set and its
topological atlas are imposed at the region stage.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Set Filter Topology ProjectivePoint

attribute [local irreducible] Positive Matrix.det

def IsProjectiveComponent (W V : Set CFrame) : Prop :=
  projClosure W = W ∧ W ⊆ V ∧ points V W ∈ irreducibleComponents (ProjectivePoint V)

def RequiredOnPlanes (B : Mat 8 8 ℝ) : ℕ → Set CFrame → Set Plane → Prop
  | 0, V, S => RegionAt B V S 0
  | n+1, V, S => RegionAt B V S (n+1) ∧
      ∀ W, IsProjectiveComponent W (algebraicBoundary B V S) → HasDimension W n →
        RequiredOnPlanes B n W (subregion B V S W)

theorem RequiredOnPlanes.toFrame {B : Mat 8 8 ℝ} {n : ℕ} {V : Set CFrame} {S : Set Plane}
    (h : RequiredOnPlanes B n V S) : ProjectiveRequired B n V S := by
  induction n generalizing V S with
  | zero => exact h
  | succ n ih =>
    refine ⟨h.1, ?_⟩
    intro W hw hd
    have hc : IsProjectiveComponent W (algebraicBoundary B V S) :=
      ⟨hw.closed, hw.subset, hw.mem_components (projClosure_idem _)⟩
    exact ih (h.2 W hc hd)

def PlaneTest (Z : Data) : Prop :=
  RequiredOnPlanes (headBlock Z) 16 univ (amplituhedron Z)

theorem planes_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ PlaneTest Z := by
  filter_upwards [projective_near] with Z h
  exact ⟨h.1, fun hp => h.2 (RequiredOnPlanes.toFrame hp)⟩

theorem planes_in_every_open {U : Set Data} (hu : RealZariskiOpen U) (hne : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ ¬ PlaneTest Z :=
  hu.meets hne planes_near

theorem planes_failure : ¬ GenericPositive PlaneTest := by
  rintro ⟨U, hu, hne, h⟩
  obtain ⟨Z,hZ,hp,ha⟩ := planes_in_every_open hu hne
  exact ha (h Z hZ hp)

theorem planes_transfer {G : ∀ k n : ℕ, Mat n (k+4) ℝ → Prop}
    (hi : ∀ Z : Data, Positive Z → G 4 10 Z → PlaneTest Z) : ¬ EverySize G :=
  projective_transfer fun Z hz hg => RequiredOnPlanes.toFrame (hi Z hz hg)

end Boundary.Pivot.Plucker

#check @Boundary.Pivot.Plucker.planes_in_every_open
#print axioms Boundary.Pivot.Plucker.planes_in_every_open
#check @Boundary.Pivot.Plucker.planes_failure
#print axioms Boundary.Pivot.Plucker.planes_failure
