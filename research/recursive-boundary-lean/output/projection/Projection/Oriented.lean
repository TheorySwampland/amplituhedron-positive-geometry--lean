import Projection.Coordinate
import Boundary.Localization
import TauCeti.Geometry.Manifold.Orientation.Lift

/-!
# Signed smooth atlases on the whole relative interior

Use the source-indexed transition signs of the Tau Ceti orientation lift.
The orientation of a parameter frame also includes the sign of its ordered
basis relative to the lift's model orientation. This includes dimension zero.
-/

noncomputable section

namespace Boundary.Canonical

open Set Projective Projectivization Topology
open scoped Manifold ContDiff

variable {ι : Type} [Fintype ι] {d : ℕ} {M : Set (RLine ι)}

/-- Smoothness and full derivative rank in a standard affine chart. -/
def ImmersionAt (g : Parameter ℝ d → RLine ι) (a : Parameter ℝ d) : Prop :=
  ∃ i, g a ∈ affineOpen i ∧ ContDiffAt ℝ ∞ (affine i ∘ g) a ∧
    Function.Injective (fderiv ℝ (affine i ∘ g) a)

/-- The charted structure uses the given subspace topology on M.
The inclusion in projective space is required to be a smooth immersion. -/
structure Oriented (d : ℕ) (M : Set (RLine ι)) where
  charts : ChartedSpace (Parameter ℝ d) M
  manifold : let _ := charts
             IsManifold 𝓘(ℝ, Parameter ℝ d) ∞ M
  embedded : ∀ (p : M) (a : Parameter ℝ d), a ∈ (charts.chartAt p).target →
    ImmersionAt (fun v => ((charts.chartAt p).symm v).val) a
  lift : let _ := charts
         TauCeti.Manifold.OrientationLift 𝓘(ℝ, Parameter ℝ d) M (Fin d)

theorem Oriented.atlas {X : Set (CLine ι)} {S : Set (RLine ι)}
    (o : Oriented d (inside X S)) : Projective.atlas d X S :=
  Affine.atlas_change_model (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm ⟨o.charts⟩

/-- Sign of the preferred chart centered at p, relative to the standard
ordered coordinates, evaluated at x in its source. -/
def Oriented.chartSign (o : Oriented d M) (p x : M) : ℤˣ :=
  let _ := o.charts
  o.lift.signAt p x * o.lift.modelOrientation.signBasis (Pi.basisFun ℝ (Fin d))

def Oriented.reverse (o : Oriented d M) : Oriented d M where
  charts := o.charts
  manifold := o.manifold
  embedded := o.embedded
  lift := let _ := o.charts;
          -o.lift

theorem Oriented.reverse_chartSign (o : Oriented d M) (p x : M) :
    o.reverse.chartSign p x = -o.chartSign p x := by
  let _ := o.charts
  simp only [Oriented.chartSign,Oriented.reverse,TauCeti.Manifold.OrientationLift.signAt,
    TauCeti.Manifold.OrientationLift.neg_modelOrientation,
    Orientation.signBasis_neg,mul_neg]
  rfl

open Classical in
/-- A coordinate expression for a parametrization near a point of M.
Its values off the parametrized locus do not enter the Jacobian. -/
def inChart (o : Oriented d M) (p : M) (g : Parameter ℝ d → RLine ι)
    (u : Parameter ℝ d) : Parameter ℝ d :=
  if h : g u ∈ M then o.charts.chartAt p ⟨g u,h⟩ else 0

/-- Test the local orientation of a parametrization using every available
preferred chart at its image point. -/
def HasSign (o : Oriented d M) (g : Parameter ℝ d → RLine ι) (u : Parameter ℝ d)
    (ε : ℤˣ) : Prop :=
  (∀ᶠ v in 𝓝 u, g v ∈ M) ∧
    ∃ h : g u ∈ M, ∀ p : M, ⟨g u,h⟩ ∈ (o.charts.chartAt p).source →
      ContDiffAt ℝ ∞ (inChart o p g) u ∧
      0 < ((ε : ℤ) : ℝ) * ((o.chartSign p ⟨g u,h⟩ : ℤ) : ℝ) *
        (fderiv ℝ (inChart o p g) u).det

/-- The sign is a genuine signed point at d = 0. -/
def pointSign (o : Oriented 0 M) (x : M) : ℂ :=
  ((o.chartSign x x : ℤ) : ℂ)

theorem pointSign_cases (o : Oriented 0 M) (x : M) :
    pointSign o x = 1 ∨ pointSign o x = -1 := by
  rcases Int.units_eq_one_or (o.chartSign x x) with h|h <;> simp [pointSign,h]

theorem pointSign_reverse (o : Oriented 0 M) (x : M) :
    pointSign o.reverse x = -pointSign o x := by
  simp [pointSign,Oriented.reverse_chartSign]

end Boundary.Canonical
