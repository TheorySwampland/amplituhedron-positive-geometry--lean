import Projection.Geometry

/-!
# The real projective point as a zero-dimensional pair

Give the actual linear equations and sign test, compute the affine
coordinate rings, and verify both normality conventions.
-/

noncomputable section

namespace Boundary.Canonical

open Set Topology Projective Projectivization MvPolynomial

variable {ι K : Type} [Field K]

def pointEquation (v : ι → K) (i j : ι) : MvPolynomial ι K :=
  X j - C (v j / v i) * X i

theorem pointEquation_homogeneous (v : ι → K) (i j : ι) :
    (pointEquation v i j).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)

theorem pointEquation_iff {v : ι → K} (hv : v ≠ 0) {i : ι} (hi : v i ≠ 0)
    {x : ι → K} (hx : x ≠ 0) :
    mk K x hx = mk K v hv ↔ ∀ j, eval x (pointEquation v i j) = 0 := by
  simp only [pointEquation,map_sub,map_mul,eval_X,eval_C,sub_eq_zero,mk_eq_mk_iff']
  constructor
  · rintro ⟨a,rfl⟩ j
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm,div_mul_cancel₀ _ hi]
  · intro h
    refine ⟨x i / v i,funext fun j => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,h j]
    ring

theorem real_point (p : RLine ι) : real {inclusion p} = {p} := by
  ext q
  exact inclusion_injective.eq_iff

theorem point_inside (p : RLine ι) : inside {inclusion p} {p} = {p} := by
  rw [inside,real_point]
  have he : (Subtype.val : ({p} : Set (RLine ι)) → RLine ι) ⁻¹' {p} = univ :=
    eq_univ_of_forall fun x => x.property
  rw [he,interior_univ,image_univ,Subtype.range_val]

theorem point_regularize (p : RLine ι) : regularize {inclusion p} {p} = {p} := by
  rw [regularize,real_point]
  have he : (Subtype.val : ({p} : Set (RLine ι)) → RLine ι) ⁻¹' {p} = univ :=
    eq_univ_of_forall fun x => x.property
  rw [he,interior_univ,closure_univ,image_univ,Subtype.range_val]

theorem point_ring (v : ι → ℂ) : Nonempty ((MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ ({v} : Set (ι → ℂ))) ≃+* ℂ) := by
  let f : MvPolynomial ι ℂ →+* ℂ := eval v
  have he : vanishingIdeal ℂ ({v} : Set (ι → ℂ)) = RingHom.ker f := by
    ext p
    rw [mem_vanishingIdeal_singleton_iff,RingHom.mem_ker]
    rfl
  rw [he]
  exact ⟨RingHom.quotientKerEquivOfSurjective (f := f) (fun x => ⟨C x,eval_C x⟩)⟩

theorem normal_point (x : CLine ι) : Normal {x} := by
  intro i hi
  obtain ⟨y,hy,h⟩ := hi
  obtain rfl : y = x := hy
  have he : affinePart {y} i = {affine i y} := by
    rw [affinePart,inter_eq_self_of_subset_left (singleton_subset_iff.mpr h),image_singleton]
  unfold ChartRing
  rw [he]
  obtain ⟨e⟩ := point_ring (affine i y)
  exact ⟨e.isDomain_iff.mpr inferInstance,IsIntegrallyClosed.of_equiv e.symm⟩

theorem closed_of_real_equations {X : Set (CLine ι)} (h : definedOverReal X) :
    @IsClosed _ (zariski ι) X := by
  let _ : TopologicalSpace (CLine ι) := zariski ι
  obtain ⟨E,hE,he⟩ := h
  apply isOpen_compl_iff.mp
  intro x hx
  change x ∉ X at hx
  rw [he] at hx
  push Not at hx
  obtain ⟨p,hp,hn⟩ := hx
  obtain ⟨d,hd⟩ := hE p hp
  exact ⟨d,_,hd.map Complex.ofRealHom,hn,fun y hy hY => hy ((he y).mp hY p hp)⟩

theorem dimension_point (x : CLine ι) :
    @topologicalKrullDim ({x} : Set (CLine ι))
      (TopologicalSpace.induced (Subtype.val : ({x} : Set (CLine ι)) → CLine ι) (zariski ι)) = 0 := by
  let _ : TopologicalSpace (CLine ι) := zariski ι
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
  let y : ({x} : Set (CLine ι)) := ⟨x,rfl⟩
  exact Order.krullDim_nonneg_iff.mpr ⟨⟨{y},isIrreducible_singleton,isClosed_singleton⟩⟩

variable [Fintype ι]

theorem point_defined (p : RLine ι) : definedOverReal {inclusion p} := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
  let v : ι → ℂ := extend p.rep
  have hv : v i ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  have hn : v ≠ 0 := fun h => hv (congrFun h i)
  have hq : inclusion p = mk ℂ v hn := by
    exact (congrArg Projective.inclusion (mk_rep p)).symm
  refine ⟨Finset.univ.image (pointEquation p.rep i),?_,?_⟩
  · intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨1,pointEquation_homogeneous _ _ _⟩
  · intro x
    rw [mem_singleton_iff,hq,← mk_rep x,pointEquation_iff hn hv x.rep_ne_zero,mk_rep]
    simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies,pointEquation,
      map_sub,map_mul,map_C,map_X,map_div₀]
    rfl

theorem point_signs (p : RLine ι) : signs {p} := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
  let T := {x : ι → ℝ | ∀ j, eval x (pointEquation p.rep i j) = 0}
  refine ⟨T,⟨{(Finset.univ.image (pointEquation p.rep i),∅)},?_,?_⟩,?_⟩
  · intro a ha f hf
    obtain rfl := Finset.mem_singleton.mp ha
    simp only [Finset.union_empty,Finset.mem_image] at hf
    obtain ⟨_,_,rfl⟩ := hf
    exact ⟨1,pointEquation_homogeneous _ _ _⟩
  · intro x
    simp [T]
  · intro x
    rw [mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨x.rep,(pointEquation_iff x.rep_ne_zero hi x.rep_ne_zero).mp rfl,x.rep_ne_zero,mk_rep _⟩
    · rintro ⟨v,hv,hn,rfl⟩
      exact ((pointEquation_iff p.rep_ne_zero hi hn).mpr hv).trans (mk_rep _)

theorem point_geometry (normal : Bool) (p : RLine ι) : Geometry normal 0 {inclusion p} {p} := by
  refine ⟨point_defined p,?_,?_,singleton_nonempty _,?_,isClosed_singleton,point_signs p,
    point_regularize p,fun _ => normal_point _⟩
  · exact @isIrreducible_singleton _ (zariski ι) _
  · exact dimension_point _
  · rw [real_point]

end Boundary.Canonical
