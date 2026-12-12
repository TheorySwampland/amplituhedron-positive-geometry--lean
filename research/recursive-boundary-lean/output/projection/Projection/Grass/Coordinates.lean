import Boundary.ProjectiveTree
import TauCeti.Topology.Grassmannian.Plucker

/-!
# The linear inclusion of the usual Plücker coordinates

Tau Ceti uses increasing column sets. The A.1 statement in this package
keeps every alternating label. One linear injection works independently
of the frame. Restriction to increasing tuples is a left inverse.
-/

noncomputable section

namespace Boundary.Projective

open Set MvPolynomial TauCeti Set.powersetCard

attribute [local irreducible] Matrix.det

variable {k : ℕ} {K : Type} [Field K]

abbrev Columns (k : ℕ) := Set.powersetCard (Fin (k + 4)) k

def increasing (j : Columns k) : Labels k := ofFinEmbEquiv.symm j

theorem increasing_injective : Function.Injective (increasing (k := k)) := by
  intro a b h
  exact ofFinEmbEquiv.symm.injective (DFunLike.ext _ _ (congrFun h))

theorem increasing_minor (A : Mat k (k+4) K) (j : Columns k) :
    minors A (increasing j) = plucker A.row j := rfl

/-- Apply the upstream signed permutation lemma once to the generic
matrix, then specialize. Thus the sign depends only on the tuple. -/
theorem uniform_sign (i : Labels k) (hi : Function.Injective i) :
    ∃ (s : Columns k) (c : K), ∀ A : Mat k (k+4) K, minors A i = c * plucker A.row s := by
  let R := MvPolynomial (Fin k × Fin (k+4)) K
  let F : Mat k (k+4) R := Matrix.of fun a b => X (a,b)
  let e : Fin k ↪ Fin (k+4) := ⟨i,hi⟩
  let s : Columns k := ofFinEmb k _ e
  obtain ⟨σ,hσ⟩ := F.exists_det_submatrix_eq_sign_mul_plucker e
  change (F.submatrix id i).det = ((σ.sign : ℤ) : R) * (F.submatrix id (increasing s)).det at hσ
  refine ⟨s,((σ.sign : ℤ) : K),fun A => ?_⟩
  let x : Fin k × Fin (k+4) → K := fun ab => A ab.1 ab.2
  have he : F.map (eval x) = A := by ext a b; simp [F,x]
  have h := congrArg (eval x) hσ
  rw [RingHom.map_det_submatrix,map_mul,map_intCast,RingHom.map_det_submatrix,he] at h
  exact h

theorem coordinate_linear (K : Type) [Field K] (i : Labels k) :
    ∃ L : (Columns k → K) →ₗ[K] K,
      (∀ A : Mat k (k+4) K, L (plucker A.row) = minors A i) ∧
        ∀ s, increasing s = i → ∀ x, L x = x s := by
  by_cases h : ∃ s, increasing s = i
  · obtain ⟨s,rfl⟩ := h
    refine ⟨LinearMap.proj s,fun _ => rfl,fun t he x => ?_⟩
    obtain rfl := increasing_injective he
    rfl
  by_cases hi : Function.Injective i
  · obtain ⟨s,c,hc⟩ := uniform_sign (K := K) i hi
    exact ⟨c • LinearMap.proj s,fun A => (hc A).symm,fun s hs => (h ⟨s,hs⟩).elim⟩
  · obtain ⟨a,b,he,hn⟩ := Function.not_injective_iff.mp hi
    refine ⟨0,fun A => ?_,fun s hs => (h ⟨s,hs⟩).elim⟩
    exact (Matrix.det_zero_of_column_eq (M := A.submatrix id i) hn (by intro r; simp [he])).symm

def alternating (k : ℕ) (K : Type) [Field K] :
    (Columns k → K) →ₗ[K] (Labels k → K) :=
  LinearMap.pi (fun i => (coordinate_linear K i).choose)

theorem alternating_apply (A : Mat k (k+4) K) :
    alternating k K (plucker A.row) = minors A :=
  funext fun i => (coordinate_linear K i).choose_spec.1 A

theorem alternating_restrict (x : Columns k → K) (s : Columns k) :
    alternating k K x (increasing s) = x s :=
  (coordinate_linear K (increasing s)).choose_spec.2 s rfl x

theorem alternating_injective : Function.Injective (alternating k K) := by
  intro x y h
  exact funext fun i => (alternating_restrict x i).symm.trans
    ((congrFun h _).trans (alternating_restrict y i))

def pad (x : Projectivization K (Columns k → K)) : Projectivization K (Labels k → K) :=
  Projectivization.map (alternating k K) alternating_injective x

theorem pad_injective : Function.Injective (pad (k := k) (K := K)) :=
  Projectivization.map_injective _ alternating_injective

end Boundary.Projective
