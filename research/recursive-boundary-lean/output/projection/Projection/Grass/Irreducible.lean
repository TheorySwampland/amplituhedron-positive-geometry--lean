import Projection.Grass.Dimension

/-!
# Irreducibility by projecting the open set of full complex frames

Use the Zariski topology in both spaces. The image includes all complex
points, with no restriction to the real-positive part.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology MvPolynomial Projectivization

attribute [local irreducible] Matrix.det

local instance frameZariski {ι : Type} : TopologicalSpace (CLine ι) := zariski ι
local instance matrixZariski {ι : Type} : TopologicalSpace (ι → ℂ) := AffineSpace.topology ι

abbrev Slots (k : ℕ) := Fin k × Fin (k+4)

variable {k : ℕ}

def universal (x : Slots k → ℂ) : Mat k (k+4) ℂ :=
  Matrix.of fun i j => x (i,j)

def universalMinor (s : Labels k) : MvPolynomial (Slots k) ℂ :=
  detList (Matrix.of fun i j => X (i,j)) s

theorem eval_universalMinor (x : Slots k → ℂ) (s : Labels k) :
    eval x (universalMinor s) = minors (universal x) s := by
  have he : (Matrix.of fun i j => (X (i,j) : MvPolynomial (Slots k) ℂ)).map (eval x) =
      universal x := by
    ext i j
    simp [universal]
  rw [universalMinor,detList,RingHom.map_det_submatrix,he]
  rfl

theorem eval_universal (x : Slots k → ℂ) (F : MvPolynomial (Labels k) ℂ) :
    eval x (aeval universalMinor F) = eval (minors (universal x)) F :=
  (comp_aeval_apply universalMinor (aeval x) F).trans
    (congrArg (fun z => aeval z F) (funext (eval_universalMinor x)))

def frames (k : ℕ) : Set (Slots k → ℂ) := {x | minors (universal x) ≠ 0}

theorem frames_open (k : ℕ) : IsOpen (frames k) := by
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine ⟨universalMinor i,?_,?_⟩
  · change eval x _ ≠ 0
    rwa [eval_universalMinor]
  · intro y hy he
    exact hy (by rw [eval_universalMinor,he];rfl)

theorem frames_irreducible (k : ℕ) : IsIrreducible (frames k) := by
  let e : Positions k := finSumFinEquiv.symm
  let Y := Chart.frame e (0 : Index k → ℂ)
  have hu : IsIrreducible (univ : Set (Slots k → ℂ)) := by
    have h := AffineSpace.irreducible_zero
      (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Slots k) ℂ))
    rw [zeroLocus_bot] at h; exact h
  exact ⟨⟨fun ij => Y ij.1 ij.2,Chart.frame_nonzero e _⟩,
    hu.2.open_subset (frames_open k) (subset_univ _)⟩

def frameMap (x : frames k) : CLine (Labels k) := mk ℂ _ x.property

theorem frameMap_continuous (k : ℕ) : Continuous (frameMap (k := k)) := by
  apply continuous_def.mpr
  intro U hu
  let O := {x : Slots k → ℂ | ∃ hx : x ∈ frames k, frameMap ⟨x,hx⟩ ∈ U}
  have he : frameMap ⁻¹' U = (Subtype.val : frames k → _) ⁻¹' O := by
    ext x
    exact ⟨fun h => ⟨x.property,h⟩,fun ⟨_,h⟩ => h⟩
  rw [he]
  apply IsOpen.preimage continuous_subtypeVal
  rintro x ⟨hx,hU⟩
  obtain ⟨d,F,hf,hp,hs⟩ := hu _ hU
  obtain ⟨g,hg,ht⟩ := frames_open k x hx
  refine ⟨g * aeval universalMinor F,?_,?_⟩
  · change eval x _ ≠ 0
    rw [map_mul,eval_universal]
    exact mul_ne_zero hg (fun h => hp ((homogeneous_vanish hx hf).mpr h))
  · intro y hy
    change eval y _ ≠ 0 at hy
    rw [map_mul,eval_universal,mul_ne_zero_iff] at hy
    exact ⟨ht hy.1,hs (fun h => hy.2 ((homogeneous_vanish _ hf).mp h))⟩

theorem frameMap_range (k : ℕ) : Set.range (frameMap (k := k)) = grass k := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,v.property,rfl⟩
  · rintro ⟨A,ha,rfl⟩
    exact ⟨⟨fun ij => A ij.1 ij.2,ha⟩,rfl⟩

theorem grass_irreducible (k : ℕ) : IsIrreducible (grass k) := by
  let _ := isIrreducible_iff_irreducibleSpace.mp (frames_irreducible k)
  rw [← frameMap_range,← image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (frameMap_continuous _).continuousOn

end Boundary.Projective
