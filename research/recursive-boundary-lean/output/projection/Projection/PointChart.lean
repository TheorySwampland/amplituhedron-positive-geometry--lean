import Projection.PointGeometry
import Projection.Reversal

/-!
# Smooth charts and orientations at a signed point

The preferred atlas is a global chart into the zero vector space. The
empty ordered basis gives positive orientation and the negative lift
gives the other choice. The signs are computed using the upstream lift.
-/

noncomputable section

namespace Boundary.Canonical

open Set Topology Projective Projectivization
open scoped Manifold ContDiff

variable {ι : Type} [Fintype ι]

theorem immersion_zero (g : Parameter ℝ 0 → RLine ι) (a : Parameter ℝ 0) :
    ImmersionAt g a := by
  obtain ⟨i,hi⟩ := exists_mem_affineOpen (g a)
  refine ⟨i,hi,?_,fun _ _ _ => Subsingleton.elim _ _⟩
  have he : affine i ∘ g = fun _ => affine i (g a) :=
    funext fun u => congrArg (affine i ∘ g) (Subsingleton.elim u a)
  rw [he]
  exact contDiffAt_const

def positiveLift (M : Type) [TopologicalSpace M] [ChartedSpace (Parameter ℝ 0) M] :
    TauCeti.Manifold.OrientationLift 𝓘(ℝ, Parameter ℝ 0) M (Fin 0) where
  modelOrientation := (Pi.basisFun ℝ (Fin 0)).orientation
  card_eq := by simp [Parameter]
  sign _ _ := 1
  locallyConstant_sign _ := IsLocallyConstant.const _
  compatible := by
    intro a b x ha hb
    rw [ContinuousLinearMap.det,LinearMap.det_eq_one_of_subsingleton]
    norm_num

def orientPoint (M : Set (RLine ι)) [Unique M] : Oriented 0 M := by
  let e := Homeomorph.homeomorphOfUnique M (Parameter ℝ 0)
  let charts := e.isOpenEmbedding.singletonChartedSpace
  exact ⟨charts,e.isOpenEmbedding.isManifold_singleton,
    fun _ _ _ => immersion_zero _ _,positiveLift M⟩

theorem orientPoint_positive (M : Set (RLine ι)) [Unique M] (x : M) :
    pointSign (orientPoint M) x = 1 := by
  let _ := (orientPoint M).charts
  have he : (orientPoint M).chartSign x x = 1 := by
    rw [Oriented.chartSign,TauCeti.Manifold.OrientationLift.signAt_of_mem _
      (mem_chart_source (Parameter ℝ 0) x)]
    change 1 * (Pi.basisFun ℝ (Fin 0)).orientation.signBasis _ = 1
    rw [Orientation.signBasis_orientation,one_mul]
  simp [pointSign,he]

theorem orientPoint_negative (M : Set (RLine ι)) [Unique M] (x : M) :
    pointSign (orientPoint M).reverse x = -1 := by
  rw [pointSign_reverse,orientPoint_positive]

def pointChart (x : CLine ι) : HolChart 0 {x} where
  chart := (Homeomorph.homeomorphOfUnique ({x} : Set (CLine ι))
    (Parameter ℂ 0)).toOpenPartialHomeomorph
  pivot := (exists_mem_affineOpen x).choose
  in_chart := by
    intro a _
    have h : ∀ q : ({x} : Set (CLine ι)), q.val ∈ affineOpen (exists_mem_affineOpen x).choose :=
      fun q => (show q.val = x from q.property).symm ▸ (exists_mem_affineOpen x).choose_spec
    exact h _
  analytic := by
    intro a _
    have h : ∀ g : Parameter ℂ 0 → ι → ℂ, AnalyticAt ℂ g a := by
      intro g
      have he : g = fun _ => g a := funext fun u => congrArg g (Subsingleton.elim u a)
      rw [he]
      exact analyticAt_const
    exact h _
  immersion := fun _ _ _ _ _ => Subsingleton.elim _ _

theorem smooth_point (x : CLine ι) : Smooth 0 {x} x :=
  ⟨pointChart x,0,mem_univ _,((pointChart x).chart.symm 0).property⟩

end Boundary.Canonical
