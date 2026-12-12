import Projection.Line.Normal

/-!
# Increasing orientation of the interval

The preferred coordinate of every interior point is t = x₁ / x₀.
The single chart has positive transitions and is a smooth immersion.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Filter Projective Projectivization
open scoped Manifold ContDiff

abbrev M := inside (univ : Set (P ℂ)) segment

theorem inside_iff (i : Fin 2) (x : P ℝ) : x ∈ M ↔ 0 < coord i x := by
  rw [M,segment_inside,positive_iff i]

theorem inside_nonempty : Nonempty M :=
  ⟨⟨param 0 (vec 1),(inside_iff 0 _).mpr (by rw [coord_param];exact zero_lt_one)⟩⟩

theorem inside_open : IsOpen M := by
  rw [M,segment_inside,← segment_interior]
  exact isOpen_interior

def position (x : M) : V ℝ := vec (coord 0 x.val)

theorem position_param (x : M) : param 0 (position x) = x.val := by
  apply param_coord
  have h := (inside_iff 0 _).mp x.property
  intro hz
  exact h.ne' (by rw [coord,affine,hz,div_zero])

theorem position_open : IsOpenEmbedding position := by
  apply IsOpenEmbedding.of_comp position (param_open 0)
  rw [show param 0 ∘ position = Subtype.val from funext position_param]
  exact inside_open.isOpenEmbedding_subtypeVal

def preferred : OpenPartialHomeomorph M (V ℝ) :=
  let _ := inside_nonempty
  position_open.toOpenPartialHomeomorph position

theorem preferred_all : preferred.source = univ := rfl

theorem preferred_inverse {u : V ℝ} (h : u ∈ preferred.target) :
    (preferred.symm u).val = param 0 u := by
  have he : position (preferred.symm u) = u := preferred.right_inv h
  exact (position_param _).symm.trans (congrArg (param 0) he)

theorem preferred_immersive (u : V ℝ) (hu : u ∈ preferred.target) :
    ImmersionAt (fun v => (preferred.symm v).val) u := by
  have he : (fun v => affine 0 (preferred.symm v).val) =ᶠ[𝓝 u]
      (fun v => affine 0 (param 0 v)) :=
    (preferred.open_target.eventually_mem hu).mono fun _ hv => congrArg _ (preferred_inverse hv)
  refine ⟨0,by dsimp only;rw [preferred_inverse hu];exact param_mem _ _,?_,?_⟩
  · exact (analytic_param 0 u).contDiffAt.congr_of_eventuallyEq he
  · change Function.Injective (fderiv ℝ (fun v => affine 0 (preferred.symm v).val) u)
    rw [he.fderiv_eq]
    exact immersion_param _ _

def increasing : Oriented 1 M := by
  let _ := preferred.singletonChartedSpace preferred_all
  let _ : IsManifold 𝓘(ℝ, V ℝ) 1 M := preferred.isManifold_singleton preferred_all
  let _ : HasGroupoid M (TauCeti.orientationPreservingGroupoid 𝓘(ℝ, V ℝ)) :=
    preferred.singleton_hasGroupoid preferred_all _
  exact ⟨preferred.singletonChartedSpace preferred_all,preferred.isManifold_singleton preferred_all,
    fun _ => preferred_immersive,TauCeti.Manifold.OrientationLift.ofHasGroupoid
      (Pi.basisFun ℝ (Fin 1)).orientation (by simp [Parameter])⟩

theorem increasing_sign (p x : M) : increasing.chartSign p x = 1 := by
  let _ := increasing.charts
  have hm : x ∈ (chartAt (V ℝ) p).source := mem_univ _
  rw [Oriented.chartSign,TauCeti.Manifold.OrientationLift.signAt_of_mem _ hm]
  change 1 * (Pi.basisFun ℝ (Fin 1)).orientation.signBasis _ = 1
  rw [Orientation.signBasis_orientation,one_mul]

variable {g : V ℝ → P ℝ} {u : V ℝ} {ε : ℤˣ}

theorem sign_iff (h : ∀ᶠ v in 𝓝 u, g v ∈ M) :
    HasSign increasing g u ε ↔
      ContDiffAt ℝ ∞ (coord 0 ∘ g) u ∧ 0 < ((ε : ℤ) : ℝ) * deriv (localParameter 0 g) (u 0) := by
  let f : V ℝ → V ℝ := fun v => vec (coord 0 (g v))
  have he (p : M) : inChart increasing p g =ᶠ[𝓝 u] f := by
    filter_upwards [h] with v hv
    rw [inChart,dite_eq_left hv]
    rfl
  have hd (hf : ContDiffAt ℝ ∞ f u) :
      (fderiv ℝ f u).det = deriv (localParameter 0 g) (u 0) := by
    have hn := (hf.differentiableAt (by simp))
    have hn' : DifferentiableAt ℝ f (vec (u 0)) := by rwa [vec_zero_apply]
    have ht := det_deriv hn'
    rw [vec_zero_apply] at ht
    exact ht
  constructor
  · rintro ⟨_,hm,hs⟩
    let p : M := ⟨g u,hm⟩
    obtain ⟨hc,ht⟩ := hs p (mem_univ _)
    have hf := hc.congr_of_eventuallyEq (he p).symm
    rw [(he p).fderiv_eq,increasing_sign,Units.val_one,Int.cast_one,mul_one,hd hf] at ht
    exact ⟨contDiffAt_pi.mp hf 0,ht⟩
  · rintro ⟨hc,ht⟩
    have hf : ContDiffAt ℝ ∞ f u := contDiffAt_pi.mpr fun _ => hc
    refine ⟨h,h.self_of_nhds,fun p _ => ⟨hf.congr_of_eventuallyEq (he p),?_⟩⟩
    rwa [(he p).fderiv_eq,increasing_sign,Units.val_one,Int.cast_one,mul_one,hd hf]

end Boundary.Canonical.Line
