import Boundary.ProjectiveComponent
import Boundary.FrameRank
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Irreducible projective sets and changes of pivot

Closed homogeneous sets are ordered by inclusion. Only irreducible sets
with an actual projective point are admitted. Changing columns permutes
the alternating minor labels and hence the defining equations. Each
nonempty irreducible set meets a standard chart after such a permutation.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open Matrix MvPolynomial Set
attribute [local irreducible] Matrix.det Matrix.inv

abbrev Cone := {T : Set CFrame // projClosure T = T ∧ IntegralSet T}

def compact (P : Affine.Variety Idx) : Cone :=
  ⟨compactify P, projClosure_idem _, (graph_prime_irreducible P).closure⟩

abbrev ColumnOrder := Equiv.Perm (Fin 8)

def permute (e : ColumnOrder) (Y : CFrame) : CFrame := Y.submatrix id e

def permLabels (e : ColumnOrder) (I : Label) : Label := e ∘ I

theorem permute_inv (e : ColumnOrder) (Y : CFrame) :
    permute e.symm (permute e Y) = Y := by
  ext i j
  simp [permute]

theorem delta_permute (e : ColumnOrder) (Y : CFrame) :
    delta (permute e Y) = delta Y ∘ permLabels e := rfl

theorem eval_permute (e : ColumnOrder) (F : HPoly) (Y : CFrame) :
    eval (delta (permute e Y)) F = eval (delta Y) (rename (permLabels e) F) := by
  rw [delta_permute, eval_rename]

theorem vanishes_permute (e : ColumnOrder) (V : Set CFrame) (F : HPoly) :
    Vanishes (permute e ⁻¹' V) F ↔ Vanishes V (rename (permLabels e.symm) F) := by
  constructor
  · intro h Y hy
    rw [← eval_permute]
    apply h
    change permute e (permute e.symm Y) ∈ V
    rwa [show permute e (permute e.symm Y) = Y from permute_inv e.symm Y]
  · intro h Y hy
    have he := h (permute e Y) hy
    rwa [← eval_permute, permute_inv] at he

theorem closed_permute (e : ColumnOrder) (V : Cone) :
    projClosure (permute e ⁻¹' V.val) = permute e ⁻¹' V.val := by
  refine Subset.antisymm ?_ (subset_projClosure _)
  intro Y hy
  change permute e Y ∈ V.val
  rw [← V.property.1]
  intro d F hf hv
  rw [eval_permute]
  apply hy d _ hf.rename_isHomogeneous
  intro Z hz
  rw [← eval_permute]
  exact hv _ hz

theorem irreducible_permute (e : ColumnOrder) (V : Cone) :
    IntegralSet (permute e ⁻¹' V.val) := by
  constructor
  · obtain ⟨Y,hy,I,hI⟩ := V.property.2.nonempty
    refine ⟨permute e.symm Y, ?_, permLabels e I, ?_⟩
    · change permute e (permute e.symm Y) ∈ V.val
      rwa [show permute e (permute e.symm Y) = Y from permute_inv e.symm Y]
    · rw [delta_permute, Function.comp_apply, show permLabels e.symm (permLabels e I) = I by
        ext i; simp [permLabels]]
      exact hI
  · intro m n F G hf hg hv
    rw [vanishes_permute, map_mul] at hv
    rw [vanishes_permute, vanishes_permute]
    exact V.property.2.prime hf.rename_isHomogeneous hg.rename_isHomogeneous hv

def switch (e : ColumnOrder) (V : Cone) : Cone :=
  ⟨permute e ⁻¹' V.val, closed_permute e V, irreducible_permute e V⟩

theorem switch_strict (e : ColumnOrder) : StrictMono (switch e) := by
  intro S T h
  refine lt_of_le_not_ge (show permute e ⁻¹' S.val ⊆ permute e ⁻¹' T.val from preimage_mono h.le) ?_
  intro hn
  apply h.not_ge
  intro Y hy
  have he : permute e (permute e.symm Y) = Y := permute_inv e.symm Y
  have hz : permute e.symm Y ∈ permute e ⁻¹' T.val := by
    change permute e (permute e.symm Y) ∈ T.val
    rwa [he]
  have hs : permute e (permute e.symm Y) ∈ S.val := hn hz
  rwa [he] at hs

theorem meets_some_chart (W : Cone) : ∃ e : ColumnOrder, (graph ⁻¹' (switch e W).val).Nonempty := by
  obtain ⟨Y,hY,J,hJ⟩ := W.property.2.nonempty
  have hr : Y.rank = 4 := by
    have h := Y.rank_submatrix_le id J
    rw [Matrix.rank_of_det_ne_zero (show (Y.submatrix id J).det ≠ 0 from hJ),
      Fintype.card_fin] at h
    exact le_antisymm (by simpa using Y.rank_le_card_height) h
  obtain ⟨I,hi,hI⟩ := (rank_iff_ordered_minor Y).mp hr
  have hp : Function.Injective pcols := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair pcols I hp hi.injective
  have hd : delta (permute e Y) pcols ≠ 0 := by
    rw [delta_permute, Function.comp_apply, show permLabels e pcols = I from funext he]
    exact hI
  obtain ⟨x,hx⟩ := exists_graph (permute e Y) hd
  have hmem : permute e Y ∈ (switch e.symm W).val := by
    change permute e.symm (permute e Y) ∈ W.val
    rwa [permute_inv]
  refine ⟨e.symm, x, graph_mem_of_mul (switch e.symm W).property.1
    (U := (permute e Y).submatrix id pcols) hd ?_⟩
  rwa [← hx]

/-! ## The complex ambient space is irreducible -/

abbrev FrameIdx := Fin 4 × Fin 8

def universalFrame (x : FrameIdx → ℂ) : CFrame := Matrix.of fun i j => x (i,j)

def universalMinor (I : Label) : MvPolynomial FrameIdx ℂ :=
  delta (Matrix.of fun i j => X (i,j)) I

theorem eval_universalMinor (x : FrameIdx → ℂ) (I : Label) :
    eval x (universalMinor I) = delta (universalFrame x) I := by
  have he : (Matrix.of fun i j => (X (i,j) : MvPolynomial FrameIdx ℂ)).map (eval x) =
      universalFrame x := by
    ext i j
    simp [universalFrame]
  rw [universalMinor, delta, RingHom.map_det_submatrix, he, delta]

theorem eval_universal (F : HPoly) (x : FrameIdx → ℂ) :
    eval x (aeval universalMinor F) = eval (delta (universalFrame x)) F := by
  have he : (fun i => aeval x (universalMinor i)) = delta (universalFrame x) :=
    funext (eval_universalMinor x)
  exact (comp_aeval_apply universalMinor (aeval x) F).trans (congrArg (fun v => aeval v F) he)

theorem vanishes_univ (F : HPoly) :
    Vanishes univ F ↔ aeval universalMinor F = 0 := by
  constructor
  · intro hv
    apply MvPolynomial.funext
    intro x
    rw [eval_universal, map_zero]
    exact hv _ (mem_univ _)
  · intro h Y _
    have he := eval_universal F (fun ij => Y ij.1 ij.2)
    rw [h, map_zero] at he
    exact he.symm

theorem irreducible_univ : IntegralSet univ := by
  refine ⟨⟨graph (0 : CPoint),mem_univ _,pcols,by rw [delta_piv]; exact one_ne_zero⟩, ?_⟩
  intro m n F G _ _ hv
  rw [vanishes_univ, map_mul, mul_eq_zero] at hv
  rwa [vanishes_univ, vanishes_univ]

def grass : Cone := ⟨univ, univ_subset_iff.mp (subset_projClosure _), irreducible_univ⟩

end Boundary.Pivot.Plucker
