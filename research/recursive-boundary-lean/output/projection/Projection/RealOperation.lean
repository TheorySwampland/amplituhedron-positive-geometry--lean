import Projection.GrassTopology
import Projection.Lift

/-!
# Pulling the full real recursion back to all frame entries

The map from full frames to planes is an open quotient map. Its inverse
images commute with closure. The map to all thirty-two real coordinates is
an embedding. For that map we intersect the closure with the ambient set
of the relative operation before taking its image.
-/

noncomputable section

namespace Boundary.ABL

open Set Topology Filter Boundary.Affine Pivot Pivot.Plucker TauCeti

def rowsHomeomorph : FullFrame ≃ₜ RealRows where
  toFun := asRows
  invFun := ofRows
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_asRows
  continuous_invFun := continuous_ofRows

theorem plane_open_quotient : IsOpenQuotientMap plane :=
  realGrassHomeomorph.symm.isOpenQuotientMap.comp
    (finiteGrassmannian.isOpenQuotientMap_frameSpan.comp rowsHomeomorph.isOpenQuotientMap)

abbrev Values := Point FrameIdx

def unpack : Frame ≃ₜ Values where
  toFun A := fun ij => A ij.1 ij.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun ij => continuous_id.matrix_elem ij.1 ij.2
  continuous_invFun := continuous_matrix fun i j => continuous_apply (i,j)

def coefficients (A : FullFrame) : Values := unpack A.val

theorem coefficients_embedding : IsEmbedding coefficients :=
  unpack.isEmbedding.comp IsEmbedding.subtypeVal

def representatives (S : Set Plane) : Set Values :=
  coefficients '' (plane ⁻¹' S)

theorem mem_representatives {S : Set Plane} {x : Values} :
    x ∈ representatives S ↔ ∃ p ∈ S, rowSpace (unpack.symm x) = p.space := by
  constructor
  · rintro ⟨Y,h,rfl⟩
    exact ⟨plane Y,h,rfl⟩
  · rintro ⟨p,hp,he⟩
    let Y : FullFrame := ⟨unpack.symm x,by rw [he,p.dimension]⟩
    exact ⟨Y,show plane Y ∈ S by rw [show plane Y = p from Plane.ext he]; exact hp,rfl⟩

theorem representatives_inter (A S : Set Plane) :
    representatives (A ∩ S) = representatives A ∩ representatives S := by
  rw [representatives,preimage_inter,image_inter coefficients_embedding.injective]
  rfl

theorem representatives_sdiff (A S : Set Plane) :
    representatives (A \ S) = representatives A \ representatives S := by
  rw [representatives,preimage_sdiff,image_sdiff coefficients_embedding.injective]
  rfl

theorem representatives_closed_in (A S : Set Plane) :
    representatives (A ∩ closure S) = representatives A ∩ closure (representatives S) := by
  unfold representatives
  rw [preimage_inter,plane_open_quotient.isOpenMap.preimage_closure_eq_closure_preimage
    plane_quotient.continuous,← image_inter_preimage,
    ← coefficients_embedding.closure_eq_preimage_closure_image]

theorem relative_complement {α : Type} [TopologicalSpace α] (A S : Set α) :
    ri A S = A \ (A ∩ closure (A \ S)) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun hcl => ?_⟩
    obtain ⟨_,⟨ha,hn⟩,hs⟩ := ((mem_closure_iff_frequently.mp hcl.2).and_eventually
      (eventually_nhdsWithin_iff.mp h)).exists
    exact hn (hs ha)
  · rintro ⟨hx,h⟩
    have hn : x ∉ closure (A \ S) := fun hc => h ⟨hx,hc⟩
    have hv : ∀ᶠ y in 𝓝 x, y ∉ closure (A \ S) :=
      isClosed_closure.isOpen_compl.eventually_mem hn
    exact ⟨hx,eventually_nhdsWithin_iff.mpr (hv.mono fun _ hy ha =>
      Classical.byContradiction fun hs => hy (subset_closure ⟨ha,hs⟩))⟩

theorem representatives_inside (A S : Set Plane) :
    representatives (inside A S) = ri (representatives A) (representatives S) := by
  rw [inside_eq,relative_complement,representatives_sdiff,representatives_closed_in,
    representatives_sdiff,relative_complement]

theorem representatives_regularize (A S : Set Plane) :
    representatives (regularize A S) =
      representatives A ∩ closure (ri (representatives A) (representatives S)) := by
  rw [regularize_eq,← inside_eq, representatives_closed_in,representatives_inside]

end Boundary.ABL
