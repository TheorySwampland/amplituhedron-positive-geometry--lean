import Projection.Orient.Immersion

/-!
# A smooth orientation at the initial level in every admissible size

The preferred chart has the whole relative interior as its source. The
inverse is immersed in the original real projective space. Either sign of
the orientation is available. No choice resolves the recursive obstruction.
-/

noncomputable section

namespace Boundary.Projective.Orient

open Set Filter Topology Projectivization Canonical
open scoped Manifold ContDiff

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {k n : ℕ} {B : Basis k} {e : Positions k} {S : Set (RLine (Labels k))}

abbrev Interior (S : Set (RLine (Labels k))) := inside (grass k) S

def parameter (B : Basis k) (e : Positions k) (x : Interior S) : Params k :=
  reorder k ℝ (position B e x)

theorem parameter_open (hk : 1 ≤ k) (hB : B.det ≠ 0) (hs : S ⊆ domain B e) :
    IsOpenEmbedding (parameter (S := S) B e) :=
  (reorder k ℝ).toHomeomorph.isOpenEmbedding.comp (position_open e hk hB hs)

variable (hk : 1 ≤ k) (hB : B.det ≠ 0) (hs : S ⊆ domain B e) (hS : (Interior S).Nonempty)

def preferred (hk : 1 ≤ k) (hB : B.det ≠ 0) (hs : S ⊆ domain B e)
    (hS : (Interior S).Nonempty) : OpenPartialHomeomorph (Interior S) (Params k) :=
  let _ := hS.to_subtype
  (parameter_open hk hB hs).toOpenPartialHomeomorph _

theorem preferred_all : (preferred hk hB hs hS).source = univ := rfl

theorem preferred_inverse {u : Params k} (h : u ∈ (preferred hk hB hs hS).target) :
    ((preferred hk hB hs hS).symm u).val = parametrization hB e u := by
  let x := (preferred hk hB hs hS).symm u
  have he : parameter B e x = u := (preferred hk hB hs hS).right_inv h
  have hi : (reorder k ℝ).symm u = position B e x := (reorder k ℝ).symm_apply_eq.mpr he.symm
  rw [parametrization,hi,position_inverse e hk hB hs]

theorem preferred_immersive (u : Params k) (hu : u ∈ (preferred hk hB hs hS).target) :
    ImmersionAt (fun v => ((preferred hk hB hs hS).symm v).val) u := by
  obtain ⟨i,hi,ha,hd⟩ := immersion hB e u
  have he : (fun v => affine i ((preferred hk hB hs hS).symm v).val) =ᶠ[𝓝 u]
      (affine i ∘ parametrization hB e) :=
    ((preferred hk hB hs hS).open_target.eventually_mem hu).mono
      fun _ hv => congrArg _ (preferred_inverse hk hB hs hS hv)
  refine ⟨i,?_,ha.congr_of_eventuallyEq he,?_⟩
  · dsimp only
    rwa [preferred_inverse hk hB hs hS hu]
  · change Function.Injective (fderiv ℝ (fun v => affine i ((preferred hk hB hs hS).symm v).val) u)
    rw [he.fderiv_eq]
    exact hd

def orientation (hk : 1 ≤ k) (hB : B.det ≠ 0) (hs : S ⊆ domain B e)
    (hS : (Interior S).Nonempty) : Oriented (4*k) (Interior S) := by
  let g := preferred hk hB hs hS
  have hg : g.source = univ := preferred_all hk hB hs hS
  let _ := g.singletonChartedSpace hg
  let _ : IsManifold 𝓘(ℝ, Params k) 1 (Interior S) := g.isManifold_singleton hg
  let _ : HasGroupoid (Interior S) (TauCeti.orientationPreservingGroupoid 𝓘(ℝ, Params k)) :=
    g.singleton_hasGroupoid hg _
  exact ⟨g.singletonChartedSpace hg,g.isManifold_singleton hg,
    fun _ => preferred_immersive hk hB hs hS,TauCeti.Manifold.OrientationLift.ofHasGroupoid
      (Pi.basisFun ℝ (Fin (4*k))).orientation (by simp [Parameter])⟩

theorem orientation_sign (p x : Interior S) :
    (orientation hk hB hs hS).chartSign p x = 1 := by
  let _ := (orientation hk hB hs hS).charts
  have hm : x ∈ (chartAt (Params k) p).source := mem_univ _
  rw [Oriented.chartSign,TauCeti.Manifold.OrientationLift.signAt_of_mem _ hm]
  change 1 * (Pi.basisFun ℝ (Fin (4*k))).orientation.signBasis _ = 1
  rw [Orientation.signBasis_orientation,one_mul]

variable {Z : Mat n (k+4) ℝ}

theorem tree_oriented (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    ∃ o : Oriented (4*k) (inside (grass k) (tree Z)),
      ∀ p x, o.chartSign p x = 1 ∧ o.reverse.chartSign p x = -1 := by
  obtain ⟨B,e,hb,ht⟩ := tree_domain hn hp
  have hi := tree_interior_nonempty hk hn hp
  exact ⟨orientation hk hb ht hi,fun p x =>
    ⟨orientation_sign hk hb ht hi p x,by rw [Oriented.reverse_chartSign,orientation_sign]⟩⟩

theorem every_oriented (k n : ℕ) (hk : 1 ≤ k) (hn : k+4 ≤ n)
    (Z : Mat n (k+4) ℝ) (hp : ∀ s : Fin (k+4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) :
    let X := Set.range (pluckerPoint (K := ℂ) (k := k))
    let S := pluckerPoint '' Set.range (project (Z := Z) hn hp)
    Geometry true (4*k) X S ∧ Nonempty (Oriented (4*k) (inside X S)) := by
  change Positive Z at hp
  dsimp only
  rw [complex_grass,projected_set hn hp]
  exact ⟨initial_geometry true hk hn hp,(tree_oriented hk hn hp).nonempty⟩

theorem fails_for_all_orientations {U : Set (Mat 10 8 ℝ)}
    (hu : RealZariskiOpen U) (hn : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ Geometry true 16 (grass 4) (tree Z) ∧
      Nonempty (Oriented 16 (inside (grass 4) (tree Z))) ∧
      ∀ (normal : Bool) (o : Oriented 16 (inside (grass 4) (tree Z)))
        (η : RationalForm 16 (grass 4)), ¬ IsCanonical normal 16 (grass 4) (tree Z) o η := by
  obtain ⟨Z,hz,hp,hf⟩ := Canonical.in_every_open hu hn
  exact ⟨Z,hz,hp,initial_geometry true (by decide) (by decide) hp,
    (tree_oriented (by decide) (by decide) hp).nonempty,fun b o η h => hf b ⟨o,η,h⟩⟩

end Boundary.Projective.Orient
