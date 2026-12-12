import Boundary.ProjectiveModel
import Projection.GrassTopology
import Projection.Region

/-!
# The real Plücker embedding and the full real locus

Use the usual quotient topology on real projective space. Every real
projective point on the complex frame variety has a real full-rank frame.
This comparison applies at singular points of all the subvarieties.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv Positive
set_option maxRecDepth 4096

theorem real_nonzero (A : FullFrame) : delta A.val ≠ 0 :=
  (minors_ne_zero A.val).mpr (by
    rw [← Matrix.finrank_span_range_row]
    exact A.property)

def frameLine (A : FullFrame) : RLine Label :=
  Projectivization.mk ℝ (delta A.val) (real_nonzero A)

theorem inclusion_frame (A : FullFrame) :
    inclusion (frameLine A) = framePoint (toComplex A.val) (full_of_dimension A.property) := by
  rw [frameLine,inclusion,Projectivization.map_mk,framePoint]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1,by rw [one_smul];exact (minors_ofReal A.val).symm⟩

theorem frameLine_iff {A B : FullFrame} :
    frameLine A = frameLine B ↔ plane A = plane B := by
  rw [← inclusion_injective.eq_iff,inclusion_frame,inclusion_frame,framePoint_eq_iff,
    ← same_plane_iff (full_of_dimension A.property) (full_of_dimension B.property)]
  exact ⟨fun h => Plane.ext h,fun he => congrArg Plane.space he⟩

def embed (p : Plane) : RLine Label := frameLine (plane_surjective p).choose

theorem embed_frame (A : FullFrame) : embed (plane A) = frameLine A :=
  frameLine_iff.mpr (plane_surjective (plane A)).choose_spec

theorem embed_injective : Function.Injective embed := by
  intro p q
  obtain ⟨A,rfl⟩ := plane_surjective p
  obtain ⟨B,rfl⟩ := plane_surjective q
  rw [embed_frame,embed_frame]
  exact frameLine_iff.mp

theorem embed_continuous : Continuous embed := by
  apply plane_quotient.continuous_iff.mpr
  have hf : Continuous fun A : FullFrame => delta A.val :=
    continuous_pi fun i => (continuous_subtypeVal.matrix_submatrix id i).matrix_det
  rw [show embed ∘ plane = frameLine from funext embed_frame]
  exact Projectivization.continuous_mk hf real_nonzero

theorem embed_closed : IsClosedEmbedding embed := by
  let _ := planeCompact
  let _ : SeparatingDual ℝ (Label → ℝ) := ⟨fun x hx => by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨ContinuousLinearMap.proj i,hi⟩⟩
  exact embed_continuous.isClosedEmbedding embed_injective

theorem real_ratios_of_inclusion {A : CFrame} {ha : Full A} {p : RLine Label}
    (he : framePoint A ha = inclusion p) : RealRatios A := by
  induction p using Projectivization.ind with | h x hx =>
  rw [framePoint,inclusion,Projectivization.map_mk,Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨c,hc⟩ := he
  have he (i : Label) : delta A i = c * (x i : ℂ) := (congrFun hc i).symm
  intro i hi j
  have h : (x i : ℂ) ≠ 0 := (mul_ne_zero_iff.mp ((he i).symm ▸ hi)).2
  exact ⟨x j / x i,by rw [he j,he i,Complex.ofReal_div,mul_left_comm,div_mul_cancel₀ _ h]⟩

theorem real_model (X : Cone) : real (model X.val) = embed '' ABL.real X := by
  ext x
  rw [real,mem_preimage,mem_model]
  constructor
  · rintro ⟨Y,hy,hf,he⟩
    obtain ⟨A,ha,hr,h⟩ := real_representative X.property.1 hy hf (real_ratios_of_inclusion he)
    let D : FullFrame := ⟨A,hr⟩
    refine ⟨plane D,⟨A,by rw [Matrix.mul_one];rfl,ha⟩,?_⟩
    apply inclusion_injective
    rw [embed_frame,inclusion_frame,← he,framePoint_eq_iff]
    exact h.symm
  · rintro ⟨p,⟨A,he,ha⟩,rfl⟩
    rw [Matrix.mul_one] at he
    let D : FullFrame := ⟨A,by rw [he,p.dimension]⟩
    rw [← (show plane D = p from Plane.ext he),embed_frame,inclusion_frame]
    exact ⟨A.map Complex.ofRealHom,ha,_,rfl⟩

theorem tree_model {Z : Data} (hz : Positive Z) : tree Z = embed '' ABL.tree Z := by
  ext x
  constructor
  · rintro ⟨C,hc,hk,hm,rfl⟩
    let A : FullFrame := ⟨C * Z,product_plane (by decide) (by decide) hc hk hz⟩
    exact ⟨plane A,⟨C,hc,hk,rfl⟩,embed_frame A⟩
  · rintro ⟨p,⟨C,hc,hk,he⟩,rfl⟩
    let A : FullFrame := ⟨C * Z,by rw [he,p.dimension]⟩
    exact ⟨C,hc,hk,real_nonzero A,(embed_frame A).symm.trans (congrArg embed (Plane.ext he))⟩

end Boundary.Projective
