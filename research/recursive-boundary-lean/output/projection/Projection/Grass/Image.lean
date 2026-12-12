import Projection.Grass.Equation
import Projection.Grass.Source
import Projection.TreeSigns

/-!
# The full subspace image with its quotient topology

Multiplication by the external matrix acts by a linear map on row vectors.
For positive data it defines a continuous map on the entire nonnegative
Grassmannian. Its exact projective image is compact and semialgebraic.
-/

noncomputable section

namespace Boundary.Projective

open Set Matrix Topology TauCeti TauCeti.finiteGrassmannian

attribute [local irreducible] Matrix.det Matrix.inv

variable {k n : ℕ} {Z : Mat n (k+4) ℝ}

def push (hn : k+4 ≤ n) (hp : Positive Z) (W : positivePart k n) : Gr ℝ k :=
  ⟨W.val.val.map Z.vecMulLinear,
    nonnegative_image_dimension (Nat.le_add_right k 4) hn hp (forgetPart k n W)⟩

theorem push_submodule (hn : k+4 ≤ n) (hp : Positive Z) (W : positivePart k n) :
    (push hn hp W).val = W.val.val.map Z.vecMulLinear := rfl

theorem push_span (hn : k+4 ≤ n) (hp : Positive Z) (W : positivePart k n)
    {A : Mat k n ℝ} (he : spanRows A = W.val.val) :
    (push hn hp W).val = spanRows (A * Z) := by
  rw [push_submodule,← he,map_spanRows]

theorem push_nonzero (hn : k+4 ≤ n) (hp : Positive Z) (W : positivePart k n)
    {A : Mat k n ℝ} (he : spanRows A = W.val.val) : minors (A * Z) ≠ 0 := by
  rw [minors_ne_zero,← Matrix.finrank_span_range_row]
  change Module.finrank ℝ (spanRows (A * Z)) = k
  exact (push_span hn hp W he) ▸ (push hn hp W).property

theorem push_frame (hn : k+4 ≤ n) (hp : Positive Z) (W : positivePart k n)
    {A : Mat k n ℝ} (he : spanRows A = W.val.val) :
    push hn hp W = frameSpan (rowFrame (A * Z) (push_nonzero hn hp W he)) :=
  Subtype.ext (push_span hn hp W he)

theorem encode_push (hn : k+4 ≤ n) (hp : Positive Z) (W : positivePart k n) :
    encode (push hn hp W) = mapPlane hn hp (forgetPart k n W) := by
  obtain ⟨A,_,he⟩ := W.property
  rw [push_frame hn hp W he,encode_matrix]
  exact (exists_image hn hp (forgetPart k n W)).choose_spec A he _

theorem push_continuous (hn : k+4 ≤ n) (hp : Positive Z) : Continuous (push hn hp) := by
  let F := frameSpan ⁻¹' positivePart k n
  let π : F → positivePart k n := (positivePart k n).restrictPreimage frameSpan
  have hπ : IsOpenQuotientMap π := isOpenQuotientMap_frameSpan.restrictPreimage _
  apply hπ.isQuotientMap.continuous_iff.mpr
  let A (f : F) := Matrix.of f.val.val
  have hA : Continuous A :=
    (continuous_subtypeVal : Continuous (fun f : finiteFullRankFrame ℝ k n => f.val)).comp
      (continuous_subtypeVal : Continuous (fun f : F => f.val))
  have hm : Continuous (fun f : F => (A f * Z).row) := hA.matrix_mul continuous_const
  have he (f : F) : spanRows (A f) = (π f).val.val := rfl
  let g (f : F) := rowFrame (A f * Z) (push_nonzero hn hp (π f) (he f))
  have hg : Continuous g := hm.subtype_mk _
  rw [show push hn hp ∘ π = frameSpan ∘ g from funext fun f => push_frame hn hp _ (he f)]
  exact continuous_frameSpan.comp hg

theorem image_range (hn : k+4 ≤ n) (hp : Positive Z) :
    tree Z = encode '' Set.range (push hn hp) := by
  rw [tree_range hn hp,← range_comp,show encode ∘ push hn hp =
    mapPlane hn hp ∘ forgetPart k n from funext (encode_push hn hp),
    (forgetPart k n).surjective.range_comp]

theorem tree_compact (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) : IsCompact (tree Z) := by
  let _ := isCompact_iff_compactSpace.mp (positivePart_compact hk n)
  rw [image_range hn hp]
  exact (isCompact_range (push_continuous hn hp)).image encode_continuous

theorem tree_closed (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) : IsClosed (tree Z) := by
  let _ : SeparatingDual ℝ (Labels k → ℝ) := ⟨fun x hx => by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨ContinuousLinearMap.proj i,hi⟩⟩
  exact (tree_compact hk hn hp).isClosed

theorem range_properties (hk : 1 ≤ k) (hn : k+4 ≤ n) (hp : Positive Z) :
    Continuous (push hn hp) ∧
    (∀ W, (push hn hp W).val = W.val.val.map Z.vecMulLinear) ∧
    tree Z = encode '' Set.range (push hn hp) ∧
    (tree Z ⊆ real (grass k)) ∧ IsCompact (tree Z) ∧ IsClosed (tree Z) ∧ signs (tree Z) :=
  ⟨push_continuous hn hp,push_submodule hn hp,image_range hn hp,tree_subset _,
    tree_compact hk hn hp,tree_closed hk hn hp,tree_signs Z⟩

end Boundary.Projective
