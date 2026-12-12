import Projection.Ordered
import Projection.Realization
import Projection.RealOperation

/-!
# Semialgebraic sets on the full real Grassmannian

Closed homogeneous equations on a real variety pull back to equations in
the frame entries. Conversely any semialgebraic family of all representatives
gives a homogeneous finite sign test on the increasing Plücker labels.
-/

noncomputable section

namespace Boundary.ABL

open Set Topology TauCeti MvPolynomial Boundary.Affine Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv Positive
set_option maxRecDepth 4096

def frameMinors (x : Values) : Point Ordered := orderedMinors (unpack.symm x)

def framePolynomial (I : Ordered) : MvPolynomial FrameIdx ℝ :=
  delta (Matrix.of fun i j => X (i,j)) I.val

theorem frameMinors_eval :
    frameMinors = (fun x i => eval x (framePolynomial i)) := by
  funext x i
  have he : (Matrix.of fun i j => (X (i,j) : MvPolynomial FrameIdx ℝ)).map (eval x) =
      unpack.symm x := by
    ext a b
    change eval x (X (a,b)) = x (a,b)
    rw [eval_X]
  rw [framePolynomial,delta,RingHom.map_det_submatrix,he]
  rfl

theorem full_frame_iff (x : Values) :
    Module.finrank ℝ (rowSpace (unpack.symm x)) = 4 ↔ frameMinors x ≠ 0 := by
  constructor
  · intro h
    exact ordered_nonzero _ ⟨_,h⟩ rfl
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact rowSpace_finrank_of_minor _ i.val hi

theorem frameMinors_preimage {D : Set (Point Ordered)} (hd : IsSemialgebraic D) :
    IsSemialgebraic (frameMinors ⁻¹' D) := by
  rw [frameMinors_eval]
  exact hd.preimage_eval _

theorem frameMinors_image {D : Set Values} (hd : IsSemialgebraic D) :
    IsSemialgebraic (frameMinors '' D) := by
  rw [frameMinors_eval]
  exact hd.image_eval _

theorem full_semialgebraic : IsSemialgebraic {x | frameMinors x ≠ 0} :=
  frameMinors_preimage (isSemialgebraic_singleton (0 : Point Ordered)).compl

theorem tree_semialgebraic {Z : Data} (hz : Positive Z) : IsSemialgebraic (representatives (tree Z)) := by
  have he : representatives (tree Z) =
      {x | frameMinors x ≠ 0} ∩ frameMinors ⁻¹' Projection.imageCone Z := by
    ext x
    rw [tree_eq,mem_representatives]
    constructor
    · rintro ⟨p,hp,ha⟩
      exact ⟨ordered_nonzero _ p ha,(Projection.imageCone_iff hz ha).mp hp⟩
    · rintro ⟨hr,hx⟩
      let p : Plane := ⟨_,(full_frame_iff x).mpr hr⟩
      exact ⟨p,(Projection.imageCone_iff hz (p := p) (A := unpack.symm x) rfl).mpr hx,rfl⟩
  rw [he]
  exact full_semialgebraic.inter (frameMinors_preimage (Projection.cone_semialgebraic _))

variable {X : Cone} {S : Set Plane}

theorem real_frame_iff {A : Frame} {p : Plane} (ha : rowSpace A = p.space) :
    p ∈ real X ↔ toComplex A ∈ X.val :=
  ⟨fun h => frame_mem X A h ha,fun h => ⟨A,by rw [Matrix.mul_one,ha],h⟩⟩

theorem real_equations_iff {E : Finset RealForm}
    (he : ∀ Y, Y ∈ X.val ↔ ∀ p ∈ E, eval (orderedDelta Y) (extendScalars p) = 0)
    (A : Frame) : toComplex A ∈ X.val ↔ ∀ p ∈ E, eval (orderedMinors A) p = 0 := by
  rw [he]
  simp only [extend_eval,Complex.ofReal_eq_zero]

theorem real_semialgebraic (h : DefinedOverReal X.val) :
    IsSemialgebraic (representatives (real X)) := by
  obtain ⟨E,_,he⟩ := h
  let D := ⋂ p ∈ (E : Set RealForm), {y : Point Ordered | eval y p = 0}
  have hd : IsSemialgebraic D := IsSemialgebraic.biInter (Finset.finite_toSet E)
    (fun p _ => isSemialgebraic_eval_eq_zero p)
  have hm : representatives (real X) = {x | frameMinors x ≠ 0} ∩ frameMinors ⁻¹' D := by
    ext x
    rw [mem_representatives]
    simp only [D,mem_inter_iff,mem_preimage,mem_iInter,mem_ofPred_eq,Finset.mem_coe]
    constructor
    · rintro ⟨p,hp,ha⟩
      exact ⟨ordered_nonzero _ p ha,(real_equations_iff he _).mp ((real_frame_iff ha).mp hp)⟩
    · rintro ⟨hr,hx⟩
      let p : Plane := ⟨_,(full_frame_iff x).mpr hr⟩
      exact ⟨p,(real_frame_iff (A := unpack.symm x) (p := p) rfl).mpr
        ((real_equations_iff he _).mpr hx),rfl⟩
  rw [hm]
  exact full_semialgebraic.inter (frameMinors_preimage hd)

theorem real_closed (h : DefinedOverReal X.val) : IsClosed (real X) := by
  obtain ⟨E,_,he⟩ := h
  apply (isQuotientMap_iff_isClosed.mp plane_quotient).2 (real X) |>.mpr
  have hc : Continuous (fun Y : FullFrame => orderedMinors Y.val) :=
    continuous_pi fun i => (continuous_subtypeVal.matrix_submatrix id i.val).matrix_det
  have hm : plane ⁻¹' real X =
      ⋂ p ∈ (E : Set RealForm), {Y : FullFrame | eval (orderedMinors Y.val) p = 0} := by
    ext Y
    rw [mem_preimage,real_frame_iff (A := Y.val) (p := plane Y) rfl,real_equations_iff he]
    simp only [mem_iInter,mem_ofPred_eq,Finset.mem_coe]
  rw [hm]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq ((MvPolynomial.continuous_eval p).comp hc) continuous_const

end Boundary.ABL
