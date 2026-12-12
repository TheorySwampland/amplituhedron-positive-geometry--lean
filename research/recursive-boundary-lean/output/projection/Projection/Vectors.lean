import Projection.GenericInterior
import Projection.Finite
import Boundary.SignCone

/-!
# Projective signs and the semialgebraic cone of all representatives

A homogeneous clause uses one representative for all signs. The saturated
cone is taken without the origin and includes both signs of each real line.
The equivalence applies in any finite projective dimension.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology Projectivization MvPolynomial TauCeti Boundary.Affine

variable {ι : Type} {S : Set (RLine ι)} {v : ι → ℝ}

def vectors (S : Set (RLine ι)) : Set (ι → ℝ) :=
  Subtype.val '' ((mk' ℝ : {v : ι → ℝ // v ≠ 0} → RLine ι) ⁻¹' S)

theorem mem_vectors : v ∈ vectors S ↔ ∃ hv : v ≠ 0, mk ℝ v hv ∈ S := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.property,hw⟩
  · rintro ⟨hv,h⟩
    exact ⟨⟨v,hv⟩,h,rfl⟩

theorem vectors_mk (hv : v ≠ 0) : v ∈ vectors S ↔ mk ℝ v hv ∈ S :=
  ⟨fun h => (mem_vectors.mp h).choose_spec,fun h => mem_vectors.mpr ⟨hv,h⟩⟩

theorem vectors_scaling (S : Set (RLine ι)) (t : ℝ) (ht : t ≠ 0) (v : ι → ℝ) :
    t • v ∈ vectors S ↔ v ∈ vectors S := by
  by_cases hv : v = 0
  · rw [hv,smul_zero]
  rw [vectors_mk (smul_ne_zero ht hv),vectors_mk hv,
    (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨t,rfl⟩]

theorem signs_vectors [Finite ι] (hs : signs S) : FiniteSigns (vectors S) := by
  obtain ⟨T,hh,he⟩ := hs
  have hv : vectors S = {x | ∃ c : ℝ, c ≠ 0 ∧ c • x ≠ 0 ∧ c • x ∈ T} := by
    ext x
    rw [mem_vectors]
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨v,hv,hn,heq⟩ := (he _).mp h
      obtain ⟨c,hc⟩ := (mk_eq_mk_iff ℝ _ _ _ _).mp heq
      exact ⟨c,c.ne_zero,by rw [show (c : ℝ) • x = v from hc]; exact hn,
        by rw [show (c : ℝ) • x = v from hc];exact hv⟩
    · rintro ⟨c,_,hn,h⟩
      have hx : x ≠ 0 := by rintro rfl;exact hn (smul_zero c)
      exact ⟨hx,(he _).mpr ⟨_,h,hn,(mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c,rfl⟩⟩⟩
  rw [hv]
  exact hh.finiteSigns_chart id (fun i => ⟨X i,fun x => (eval_X i).symm⟩)

theorem semialgebraic_finiteSigns {T : Set (ι → ℝ)} (h : FiniteSigns T) :
    IsSemialgebraic T := by
  obtain ⟨L,hl⟩ := h.basicUnion
  let B (a : Clause ι) :=
    (⋂ p ∈ (a.1 : Set (MvPolynomial ι ℝ)), {x | eval x p = 0}) ∩ (⋂ p ∈ (a.2 : Set (MvPolynomial ι ℝ)), {x | 0 < eval x p})
  have he : T = ⋃ a ∈ (L : Set _), B a := by
    ext x
    simp only [B,mem_iUnion,mem_inter_iff,mem_iInter,Finset.mem_coe,mem_ofPred_eq,exists_prop]
    exact hl x
  rw [he]
  exact IsSemialgebraic.biUnion L.finite_toSet fun a _ =>
    (IsSemialgebraic.biInter a.1.finite_toSet fun p _ => isSemialgebraic_eval_eq_zero p).inter
    (IsSemialgebraic.biInter a.2.finite_toSet fun p _ => isSemialgebraic_eval_pos p)

theorem signs_iff [Finite ι] : signs S ↔ IsSemialgebraic (vectors S) := by
  refine ⟨fun h => semialgebraic_finiteSigns (signs_vectors h),fun hs => ?_⟩
  refine ⟨_,sections_signs (finiteSigns_of_semialgebraic hs),fun x => ?_⟩
  constructor
  · intro hx
    have hv : x.rep ∈ vectors S := (vectors_mk x.rep_ne_zero).mpr (by rwa [mk_rep])
    obtain ⟨c,_,hn,hc⟩ := (sections_iff (vectors_scaling S) x.rep_ne_zero).mp hv
    exact ⟨_,hc,hn,((mk_eq_mk_iff' ℝ _ _ _ x.rep_ne_zero).mpr ⟨c,rfl⟩).trans (mk_rep _)⟩
  · rintro ⟨w,hw,hn,rfl⟩
    exact (vectors_mk hn).mp ((sections_iff (vectors_scaling S) hn).mpr
      ⟨1,one_ne_zero,by rw [one_smul];exact hn,by rw [one_smul];exact hw⟩)

theorem vectors_inter (A S : Set (RLine ι)) :
    vectors (A ∩ S) = vectors A ∩ vectors S := by
  unfold vectors
  rw [preimage_inter,image_inter Subtype.val_injective]

theorem vectors_sdiff (A S : Set (RLine ι)) :
    vectors (A \ S) = vectors A \ vectors S := by
  unfold vectors
  rw [preimage_sdiff,image_sdiff Subtype.val_injective]

theorem vectors_relative_closure (A S : Set (RLine ι)) :
    vectors (A ∩ closure S) = vectors A ∩ closure (vectors S) := by
  unfold vectors
  rw [preimage_inter,isOpenMap_mk'.preimage_closure_eq_closure_preimage continuous_mk',
    ← image_inter_preimage,← IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]

end Boundary.Projective
