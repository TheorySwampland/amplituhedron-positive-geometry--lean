import Boundary.ProjectiveSign
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.KrullDimension
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A.1 and the real part of P1 in ordinary projective spaces

Both carriers are Mathlib projectivizations. The real projective space has
the usual quotient topology. On complex lines use the Zariski topology
defined by homogeneous polynomials. These definitions work in arbitrary
finite projective dimension and do not refer to the special four cuts.
-/

noncomputable section

namespace Boundary.Projective

open Set MvPolynomial Topology

abbrev CLine (ι : Type) := Projectivization ℂ (ι → ℂ)
abbrev RLine (ι : Type) := Projectivization ℝ (ι → ℝ)

variable {ι : Type}

def nonzeroSet (F : MvPolynomial ι ℂ) : Set (CLine ι) := {p | eval p.rep F ≠ 0}

/-- The topology of opens locally given by a nonvanishing homogeneous form. -/
@[instance_reducible] def zariski (ι : Type) : TopologicalSpace (CLine ι) where
  IsOpen U := ∀ p ∈ U, ∃ d : ℕ, ∃ F : MvPolynomial ι ℂ, F.IsHomogeneous d ∧
    p ∈ nonzeroSet F ∧ nonzeroSet F ⊆ U
  isOpen_univ := by
    intro p _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
    exact ⟨1,X i,isHomogeneous_X _ _,show eval p.rep (X i) ≠ 0 by rw [eval_X];exact hi,
      subset_univ _⟩
  isOpen_inter := by
    intro S T hs ht p hp
    obtain ⟨m,F,hf,hpF,hF⟩ := hs p hp.1
    obtain ⟨n,G,hg,hpG,hG⟩ := ht p hp.2
    have he : nonzeroSet (F * G) = nonzeroSet F ∩ nonzeroSet G := by
      ext q
      change eval q.rep (F * G) ≠ 0 ↔ eval q.rep F ≠ 0 ∧ eval q.rep G ≠ 0
      rw [map_mul,mul_ne_zero_iff]
    exact ⟨_,_,hf.mul hg,he ▸ (show p ∈ nonzeroSet F ∩ nonzeroSet G from ⟨hpF,hpG⟩),
      he ▸ inter_subset_inter hF hG⟩
  isOpen_sUnion := by
    intro u hu p hp
    obtain ⟨T,hT,hpt⟩ := hp
    obtain ⟨d,F,hf,hxF,hF⟩ := hu T hT p hpt
    exact ⟨d,F,hf,hxF,hF.trans (subset_sUnion_of_mem hT)⟩

local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

def extend : (ι → ℝ) →ₛₗ[Complex.ofRealHom] (ι → ℂ) where
  toFun x i := Complex.ofReal (x i)
  map_add' x y := funext fun i => Complex.ofReal_add (x i) (y i)
  map_smul' r x := funext fun i => Complex.ofReal_mul r (x i)

theorem extend_injective : Function.Injective (extend (ι := ι)) :=
  fun _ _ h => funext fun i => Complex.ofReal_injective (congrFun h i)

/-- The usual inclusion of real projective points in complex projective space. -/
def inclusion : RLine ι → CLine ι := Projectivization.map extend extend_injective

theorem inclusion_injective : Function.Injective (inclusion (ι := ι)) := by
  intro p q he
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  rw [inclusion,Projectivization.map_mk,Projectivization.map_mk,
    Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨c,hc⟩ := he
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c.re,?_⟩
  funext i
  have hi : c * (y i : ℂ) = (x i : ℂ) := congrFun hc i
  simpa using congrArg Complex.re hi

def real (X : Set (CLine ι)) := inclusion ⁻¹' X

def inside (X : Set (CLine ι)) (S : Set (RLine ι)) : Set (RLine ι) :=
  (Subtype.val : real X → RLine ι) '' interior ((Subtype.val : real X → RLine ι) ⁻¹' S)

def boundary (X : Set (CLine ι)) (S : Set (RLine ι)) := S \ inside X S

def algebraic (X : Set (CLine ι)) (S : Set (RLine ι)) : Set (CLine ι) :=
  closure (inclusion '' boundary X S)

def divisor (X : Set (CLine ι)) (S : Set (RLine ι)) (Y : Set (CLine ι)) (n : ℕ) : Prop :=
  Y ⊆ algebraic X S ∧
  (Subtype.val : algebraic X S → CLine ι) ⁻¹' Y ∈ irreducibleComponents (algebraic X S) ∧
  topologicalKrullDim Y = n

def regularize (X : Set (CLine ι)) (S : Set (RLine ι)) : Set (RLine ι) :=
  (Subtype.val : real X → RLine ι) '' closure (interior ((Subtype.val : real X → RLine ι) ⁻¹' S))

def piece (X : Set (CLine ι)) (S : Set (RLine ι)) (Y : Set (CLine ι)) :=
  regularize Y (real Y ∩ boundary X S)

def definedOverReal (X : Set (CLine ι)) : Prop :=
  ∃ E : Finset (MvPolynomial ι ℝ), (∀ p ∈ E, ∃ d, p.IsHomogeneous d) ∧
    ∀ x, x ∈ X ↔ ∀ p ∈ E, eval x.rep (MvPolynomial.map Complex.ofRealHom p) = 0

def signs (S : Set (RLine ι)) : Prop :=
  ∃ T : Set (ι → ℝ), Affine.HomogeneousUnion T ∧
    ∀ x, x ∈ S ↔ ∃ v ∈ T, ∃ hv : v ≠ 0, Projectivization.mk ℝ v hv = x

def atlas (n : ℕ) (X : Set (CLine ι)) (S : Set (RLine ι)) : Prop :=
  Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (inside X S))

/-- Unoriented necessary conditions. The real dimension test here is the
atlas on the entire relative interior. No differential forms are included. -/
structure Region (n : ℕ) (X : Set (CLine ι)) (S : Set (RLine ι)) : Prop where
  equations : definedOverReal X
  irreducible : IsIrreducible X
  dimension : topologicalKrullDim X = n
  nonempty : S.Nonempty
  subset : S ⊆ real X
  closed : IsClosed S
  semialgebraic : signs S
  dense : regularize X S = S
  charts : atlas n X S

def Recursive : ℕ → Set (CLine ι) → Set (RLine ι) → Prop
  | 0, X, S => Region 0 X S ∧ X.Subsingleton ∧ S = real X
  | n+1, X, S => Region (n+1) X S ∧
      ∀ Y, divisor X S Y n → Recursive n Y (piece X S Y)

/-- Strip the test down to the manifold requirement and propagation only. -/
def Atlases : ℕ → Set (CLine ι) → Set (RLine ι) → Prop
  | 0, X, S => atlas 0 X S
  | n+1, X, S => atlas (n+1) X S ∧
      ∀ Y, divisor X S Y n → Atlases n Y (piece X S Y)

theorem Recursive.atlases {n : ℕ} {X : Set (CLine ι)} {S : Set (RLine ι)}
    (h : Recursive n X S) : Atlases n X S := by
  induction n generalizing X S with
  | zero => exact h.1.charts
  | succ n ih => exact ⟨h.1.charts,fun Y hd => ih (h.2 Y hd)⟩

end Boundary.Projective
