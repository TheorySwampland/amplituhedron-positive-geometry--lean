import Boundary.ComplexPlane

/-!
# The projective Zariski topology on the point model

Equip the space of lines with its principal homogeneous opens locally
in this file. This topology is kept distinct from quotient topologies
coming from the ordinary topology on the scalar field. Every homogeneous
closed set used for the boundary computation embeds as a closed subset.
-/

noncomputable section

namespace Boundary.Pivot.Plucker

open MvPolynomial Set Topology

abbrev Lines := Projectivization ℂ (Label → ℂ)

def principal (F : HPoly) : Set Lines := {p | eval p.rep F ≠ 0}

@[instance_reducible] def zariskiLines : TopologicalSpace Lines where
  IsOpen U := ∀ p ∈ U, ∃ d : ℕ, ∃ F : HPoly, F.IsHomogeneous d ∧
    p ∈ principal F ∧ principal F ⊆ U
  isOpen_univ := by
    intro p _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
    exact ⟨1,X i,isHomogeneous_X _ _,show eval p.rep (X i) ≠ 0 by rw [eval_X]; exact hi,
      subset_univ _⟩
  isOpen_inter := by
    intro S T hs ht p hp
    obtain ⟨m,F,hf,hpF,hF⟩ := hs p hp.1
    obtain ⟨n,G,hg,hpG,hG⟩ := ht p hp.2
    have he : principal (F * G) = principal F ∩ principal G := by
      ext q
      change eval q.rep (F * G) ≠ 0 ↔ eval q.rep F ≠ 0 ∧ eval q.rep G ≠ 0
      rw [map_mul,mul_ne_zero_iff]
    exact ⟨_,_,hf.mul hg,he ▸ (show p ∈ principal F ∩ principal G from ⟨hpF,hpG⟩),
      he ▸ inter_subset_inter hF hG⟩
  isOpen_sUnion := by
    intro u hu p hp
    obtain ⟨T,hT,hpt⟩ := hp
    obtain ⟨d,F,hf,hxF,hF⟩ := hu T hT p hpt
    exact ⟨d,F,hf,hxF,hF.trans (subset_sUnion_of_mem hT)⟩

local instance : TopologicalSpace Lines := zariskiLines

theorem framePoint_eval_zero {d : ℕ} {F : HPoly} (hf : F.IsHomogeneous d)
    (Y : CFrame) (h : Full Y) :
    eval (framePoint Y h).rep F = 0 ↔ eval (delta Y) F = 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ h.delta_ne
  change (a : ℂ) • delta Y = (framePoint Y h).rep at ha
  rw [← ha,hf.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ a.ne_zero)]

namespace ProjectivePoint

variable {V : Set CFrame}

def line (x : ProjectivePoint V) : Lines := framePoint x.repFrame x.repFrame_spec.2.1

theorem line_eq (x : ProjectivePoint V) {Y : CFrame} (hy : Full Y)
    (he : x.conditions = homogeneousAt Y) : x.line = framePoint Y hy :=
  (framePoint_eq_iff _ _).mpr (x.repFrame_spec.2.2.symm.trans he)

theorem line_injective (V : Set CFrame) : Function.Injective (line (V := V)) := by
  intro x y he
  apply ext_conditions
  rw [x.repFrame_spec.2.2,y.repFrame_spec.2.2]
  exact (framePoint_eq_iff x.repFrame_spec.2.1 y.repFrame_spec.2.1).mp he

theorem mem_principal_line {d : ℕ} {F : HPoly} (hf : F.IsHomogeneous d)
    (x : ProjectivePoint V) : x.line ∈ principal F ↔ x ∈ basic V F :=
  (not_congr (framePoint_eval_zero hf x.repFrame x.repFrame_spec.2.1)).trans
    (mem_basic_iff x.repFrame_spec.2.2 hf).symm

theorem line_inducing (V : Set CFrame) : IsInducing (line (V := V)) := by
  refine ⟨TopologicalSpace.ext (funext fun U => propext ?_)⟩
  change IsOpen U ↔ ∃ T : Set Lines, IsOpen T ∧ line ⁻¹' T = U
  constructor
  · intro hu
    let T : Set Lines := {p | ∃ d : ℕ, ∃ F : HPoly, F.IsHomogeneous d ∧
      p ∈ principal F ∧ basic V F ⊆ U}
    refine ⟨T,?_,?_⟩
    · rintro p ⟨d,F,hf,hp,hF⟩
      exact ⟨d,F,hf,hp,fun _ hq => ⟨d,F,hf,hq,hF⟩⟩
    · ext x
      constructor
      · rintro ⟨d,F,hf,hp,hF⟩
        exact hF ((mem_principal_line hf x).mp hp)
      · intro hx
        obtain ⟨d,F,hf,hp,hF⟩ := hu x hx
        exact ⟨d,F,hf,(mem_principal_line hf x).mpr hp,hF⟩
  · rintro ⟨T,hT,rfl⟩ x hx
    obtain ⟨d,F,hf,hp,hF⟩ := hT x.line hx
    exact ⟨d,F,hf,(mem_principal_line hf x).mp hp,
      fun y hy => hF ((mem_principal_line hf y).mpr hy)⟩

/-- Every equation used below is an ordinary projective homogeneous
equation, including the quartics cutting out the ambient Grassmannian. -/
theorem mem_line_range (hc : projClosure V = V) (p : Lines) :
    p ∈ Set.range (line (V := V)) ↔
      ∀ d : ℕ, ∀ F : HPoly, F.IsHomogeneous d → Vanishes V F → eval p.rep F = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ _ F hf hv
    exact (framePoint_eval_zero hf _ x.repFrame_spec.2.1).mpr (hv _ x.repFrame_spec.1)
  · intro hp
    have hq : ∀ I J, eval p.rep (MvPolynomial.map (Int.castRingHom ℂ) (quartic ℤ I J)) = 0 := by
      intro I J
      rw [map_quartic]
      exact hp _ _ (quartic_homogeneous _ _ _) (fun Y _ => quartic_vanishes Y _ _)
    obtain ⟨Y,hy,he⟩ := (frame_image_iff p.rep p.rep_ne_zero).mpr hq
    rw [Projectivization.mk_rep] at he
    have hY : Y ∈ V := by
      rw [← hc]
      intro d F hf hv
      apply (framePoint_eval_zero hf Y hy).mp
      rw [he]
      exact hp d F hf hv
    let x : ProjectivePoint V := ⟨homogeneousAt Y,⟨Y,hY,hy,rfl⟩⟩
    exact ⟨x,(line_eq x hy rfl).trans he⟩

theorem line_closedEmbedding (hc : projClosure V = V) :
    IsClosedEmbedding (line (V := V)) := by
  refine ⟨⟨line_inducing _,line_injective _⟩,?_⟩
  rw [← isOpen_compl_iff]
  intro p hp
  change p ∉ Set.range (line (V := V)) at hp
  rw [mem_line_range hc] at hp
  push Not at hp
  obtain ⟨d,F,hf,hv,hn⟩ := hp
  exact ⟨d,F,hf,hn,fun q hq h =>
    hq ((mem_line_range hc q).mp h d F hf hv)⟩

theorem grass_line_range (p : Lines) :
    p ∈ Set.range (line (V := grass.val)) ↔
      ∀ I J, eval p.rep (MvPolynomial.map (Int.castRingHom ℂ) (quartic ℤ I J)) = 0 := by
  rw [← frame_image_iff p.rep p.rep_ne_zero, Projectivization.mk_rep]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.repFrame,x.repFrame_spec.2.1,rfl⟩
  · rintro ⟨Y,hY,rfl⟩
    let x : ProjectivePoint grass.val := ⟨homogeneousAt Y,⟨Y,Set.mem_univ _,hY,rfl⟩⟩
    exact ⟨x,line_eq x hY rfl⟩

end ProjectivePoint
end Boundary.Pivot.Plucker
