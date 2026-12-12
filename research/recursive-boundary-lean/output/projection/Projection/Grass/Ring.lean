import Projection.Grass.Chart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Standard chart rings of the Grassmannian

The coordinate ratios of a normalized representative are polynomials in
the free entries. The inverse uses only the one-column replacements.
Each nonempty affine chart ring in the normality predicate is therefore
a polynomial ring in precisely 4k variables.
-/

noncomputable section

namespace Boundary.Projective.Chart

open Set Matrix Projectivization Canonical MvPolynomial

attribute [local irreducible] Matrix.det Matrix.inv

variable {k : ℕ} (e : Positions k)

section Field

variable {K : Type} [Field K] {V : Set (Projectivization K (Labels k → K))}

def coords (x : Projectivization K (Labels k → K)) : Index k → K :=
  fun i => affine (pivot e) x (entry e i)

theorem coords_param (x : Index k → K) : coords e (param e x) = x :=
  funext (recover e x)

def chart (hV : V = Set.range encode) (x : Index k → K) : V :=
  ⟨param e x,hV.symm ▸ (mem_range_encode _).mpr ⟨_,frame_nonzero e x,rfl⟩⟩

theorem chart_injective (hV : V = Set.range encode) : Function.Injective (chart e hV) :=
  fun _ _ h => param_injective e (congrArg Subtype.val h)

theorem image_chart (hV : V = Set.range encode) (U : Set (Index k → K)) :
    chart e hV '' U = Subtype.val ⁻¹' (affineOpen (pivot e) ∩ coords e ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨param_mem _ _,show coords e (param e y) ∈ U by rwa [coords_param]⟩
  · rintro ⟨hx,hu⟩
    have hv : x.val ∈ Set.range (param e) :=
      (range_param (K := K) e).symm ▸ (show x.val ∈ Set.range encode ∩ affineOpen (pivot e)
        from ⟨hV ▸ x.property,hx⟩)
    obtain ⟨y,hy⟩ := hv
    exact ⟨y,by rw [← coords_param e y,hy];exact hu,Subtype.ext hy⟩

theorem chart_cover (hV : V = Set.range encode) (x : V) :
    ∃ e : Positions k, x ∈ Set.range (chart e hV) := by
  obtain ⟨e,y,hy⟩ := cover (show x.val ∈ Set.range encode from hV ▸ x.property)
  exact ⟨e,y,Subtype.ext hy⟩

def polynomial (K : Type) [Field K] (I : Labels k) : MvPolynomial (Index k) K :=
  detList (frame e X) I

theorem eval_polynomial (y : Index k → K) (I : Labels k) :
    eval y (polynomial e K I) = minors (frame e y) I := by
  have he : (frame e (X : Index k → MvPolynomial (Index k) K)).map (eval y) = frame e y := by
    ext i j
    simp only [frame,Matrix.map_apply,submatrix_apply]
    cases e j with
    | inl a => simp [Matrix.one_apply]
    | inr b => simp
  rw [polynomial,detList,RingHom.map_det_submatrix,he]
  rfl

end Field

def restrict (e : Positions k) :
    MvPolynomial (Labels k) ℂ →+* MvPolynomial (Index k) ℂ :=
  (aeval (polynomial e ℂ)).toRingHom

theorem eval_restrict (y : Index k → ℂ) (F : MvPolynomial (Labels k) ℂ) :
    eval y (restrict e F) = eval (minors (frame e y)) F := by
  have h : (fun i => aeval y (polynomial e ℂ i)) = minors (frame e y) :=
    funext (eval_polynomial e y)
  exact (comp_aeval_apply (polynomial e ℂ) (aeval y) F).trans
    (congrArg (fun z => aeval z F) h)

theorem restrict_onto : Function.Surjective (restrict e) := by
  intro f
  refine ⟨rename (entry e) f,MvPolynomial.funext fun y => ?_⟩
  rw [eval_restrict,eval_rename]
  have h : minors (frame e y) ∘ entry e = y := funext (frame_entry e y)
  rw [h]

theorem restrict_ideal :
    vanishingIdeal ℂ (affinePart (grass k) (pivot e)) = RingHom.ker (restrict e) := by
  have he : affinePart (grass k) (pivot e) = Set.range (fun y : Index k → ℂ => minors (frame e y)) := by
    rw [affinePart,grass_eq_range,← range_param,← range_comp]
    exact congrArg Set.range (funext (param_affine e))
  ext F
  rw [he,mem_vanishingIdeal_iff,RingHom.mem_ker]
  constructor
  · intro h
    exact MvPolynomial.funext fun y => (eval_restrict e y F).trans
      ((h _ ⟨y,rfl⟩).trans (map_zero _).symm)
  · rintro h _ ⟨y,rfl⟩
    exact (eval_restrict e y F).symm.trans (by rw [h,map_zero])

def ringEquiv (e : Positions k) : ChartRing (grass k) (pivot e) ≃+* MvPolynomial (Index k) ℂ := by
  unfold ChartRing
  rw [restrict_ideal]
  exact RingHom.quotientKerEquivOfSurjective (restrict_onto e)

theorem normal (k : ℕ) : Canonical.Normal (grass k) := by
  rintro I ⟨x,hx,hi⟩
  rw [grass_eq_range] at hx
  obtain ⟨e,rfl⟩ := pivot_of_mem hx hi
  exact ⟨(ringEquiv e).isDomain_iff.mpr inferInstance,IsIntegrallyClosed.of_equiv (ringEquiv e).symm⟩

end Boundary.Projective.Chart
