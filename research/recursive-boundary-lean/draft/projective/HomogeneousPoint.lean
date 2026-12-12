import Boundary.ProjectiveComponent
import Mathlib.Topology.Irreducible
import Mathlib.Tactic.LinearCombination

/-!
# Irreducible components on projective points

A complex point is the system of homogeneous equations satisfied by a
nonzero vector of maximal minors. Equality here is exactly equality up to a
common nonzero complex scalar. The topology has the usual principal opens.
This file compares the frame calculation to Mathlib's irreducibleComponents.
-/

noncomputable section

namespace Boundary.Pivot.Plucker
open MvPolynomial Set

def Full (Y : CFrame) : Prop := ∃ I : Label, delta Y I ≠ 0

def homogeneousAt (Y : CFrame) : Set HPoly :=
  {F | (∃ d : ℕ, F.IsHomogeneous d) ∧ eval (delta Y) F = 0}

theorem homogeneousAt_iff {Y : CFrame} {d : ℕ} {F : HPoly} (hf : F.IsHomogeneous d) :
    F ∈ homogeneousAt Y ↔ eval (delta Y) F = 0 :=
  ⟨fun h => h.2, fun h => ⟨⟨d, hf⟩, h⟩⟩

/-- There is no collapsed zero vector, and no identification of distinct
projective points by the encoding as equations. -/
theorem homogeneousAt_eq_iff {Y Z : CFrame} (hZ : Full Z) :
    homogeneousAt Y = homogeneousAt Z ↔ ∃ t : ℂ, t ≠ 0 ∧ delta Y = t • delta Z := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := hZ
    have hi' : delta Y i ≠ 0 := by
      intro hy
      have h : X i ∈ homogeneousAt Y := (homogeneousAt_iff (isHomogeneous_X ℂ i)).mpr
        (by rw [eval_X, hy])
      rw [he, homogeneousAt_iff (isHomogeneous_X ℂ i), eval_X] at h
      exact hi h
    refine ⟨delta Y i / delta Z i, div_ne_zero hi' hi, ?_⟩
    funext j
    let F : HPoly := C (delta Z i) * X j + C (-delta Z j) * X i
    have hf : F.IsHomogeneous 1 :=
      ((isHomogeneous_X ℂ j).C_mul _).add ((isHomogeneous_X ℂ i).C_mul _)
    have hv : F ∈ homogeneousAt Z := by
      rw [homogeneousAt_iff hf]
      simp only [F, map_add, map_mul, eval_C, eval_X]
      ring
    rw [← he, homogeneousAt_iff hf] at hv
    simp only [F, map_add, map_mul, eval_C, eval_X] at hv
    change delta Y j = delta Y i / delta Z i * delta Z j
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination hv
  · rintro ⟨t,ht,he⟩
    ext F
    constructor
    · rintro ⟨⟨d,hf⟩, hv⟩
      rw [he, hf.eval_smul] at hv
      exact ⟨⟨d,hf⟩, (mul_eq_zero.mp hv).resolve_left (pow_ne_zero d ht)⟩
    · rintro ⟨⟨d,hf⟩, hv⟩
      exact ⟨⟨d,hf⟩, by rw [he, hf.eval_smul, hv, mul_zero]⟩

structure ProjectivePoint (V : Set CFrame) where
  conditions : Set HPoly
  represented : ∃ Y ∈ V, Full Y ∧ conditions = homogeneousAt Y

namespace ProjectivePoint

variable {V W : Set CFrame}

def basic (V : Set CFrame) (F : HPoly) : Set (ProjectivePoint V) :=
  {x | F ∉ x.conditions}

theorem mem_basic_iff {x : ProjectivePoint V} {Y : CFrame} {d : ℕ} {F : HPoly}
    (h : x.conditions = homogeneousAt Y) (hf : F.IsHomogeneous d) :
    x ∈ basic V F ↔ eval (delta Y) F ≠ 0 := by
  change F ∉ x.conditions ↔ _
  rw [h, homogeneousAt_iff hf]

theorem basic_mul {m n : ℕ} {F G : HPoly} (hf : F.IsHomogeneous m) (hg : G.IsHomogeneous n) :
    basic V (F * G) = basic V F ∩ basic V G := by
  ext x
  obtain ⟨Y, -, -, hx⟩ := x.represented
  rw [mem_inter_iff, mem_basic_iff hx (hf.mul hg), mem_basic_iff hx hf,
    mem_basic_iff hx hg, map_mul, mul_ne_zero_iff]

instance (V : Set CFrame) : TopologicalSpace (ProjectivePoint V) where
  IsOpen U := ∀ x ∈ U, ∃ d : ℕ, ∃ F : HPoly, F.IsHomogeneous d ∧
    x ∈ basic V F ∧ basic V F ⊆ U
  isOpen_univ := by
    intro x _
    obtain ⟨Y,-,⟨i,hi⟩,hx⟩ := x.represented
    exact ⟨1, X i, isHomogeneous_X _ _, (mem_basic_iff hx (isHomogeneous_X _ _)).mpr
      (by rw [eval_X]; exact hi), subset_univ _⟩
  isOpen_inter := by
    intro U T hu ht x hx
    obtain ⟨m,F,hf,hxF,hF⟩ := hu x hx.1
    obtain ⟨n,G,hg,hxG,hG⟩ := ht x hx.2
    refine ⟨m+n, F * G, hf.mul hg, ?_⟩
    rw [basic_mul hf hg]
    exact ⟨⟨hxF,hxG⟩, inter_subset_inter hF hG⟩
  isOpen_sUnion := by
    intro u hu x hx
    obtain ⟨T,ht,hxt⟩ := hx
    obtain ⟨d,F,hf,hxF,hF⟩ := hu T ht x hxt
    exact ⟨d,F,hf,hxF,hF.trans (subset_sUnion_of_mem ht)⟩

theorem basic_open {d : ℕ} {F : HPoly} (hf : F.IsHomogeneous d) : IsOpen (basic V F) :=
  fun _ hx => ⟨d,F,hf,hx,Subset.rfl⟩

/-- Ignore the zero vector of maximal minors in all representatives. -/
def points (V W : Set CFrame) : Set (ProjectivePoint V) :=
  {x | ∃ Y ∈ W, Full Y ∧ x.conditions = homogeneousAt Y}

def reps (U : Set (ProjectivePoint V)) : Set CFrame :=
  {Y | Y ∈ V ∧ Full Y ∧ ∃ x ∈ U, x.conditions = homogeneousAt Y}

theorem reps_irreducible {U : Set (ProjectivePoint V)} (h : IsIrreducible U) :
    IntegralSet (reps U) := by
  constructor
  · obtain ⟨x,hx⟩ := h.1
    obtain ⟨Y,hy,hr,he⟩ := x.represented
    exact ⟨Y,⟨hy,hr,x,hx,he⟩,hr⟩
  intro m n F G hf hg hv
  by_contra hn
  have h1 : ¬ Vanishes (reps U) F := fun hh => hn (.inl hh)
  have h2 : ¬ Vanishes (reps U) G := fun hh => hn (.inr hh)
  unfold Vanishes at h1 h2
  push Not at h1 h2
  obtain ⟨Y,⟨-,-,x,hx,he⟩,hy⟩ := h1
  obtain ⟨Z,⟨-,-,y,hy',he'⟩,hz⟩ := h2
  obtain ⟨z,hu,hf',hg'⟩ := h.2 _ _ (basic_open hf) (basic_open hg)
    ⟨x,hx,(mem_basic_iff he hf).mpr hy⟩ ⟨y,hy',(mem_basic_iff he' hg).mpr hz⟩
  obtain ⟨A,ha,hr,hz'⟩ := z.represented
  have ha' := hv A ⟨ha,hr,z,hu,hz'⟩
  rw [map_mul] at ha'
  exact (mul_ne_zero ((mem_basic_iff hz' hf).mp hf') ((mem_basic_iff hz' hg).mp hg')) ha'

end ProjectivePoint

theorem IntegralSet.good_nonzero {W : Set CFrame} {d : ℕ} {F : HPoly} (h : IntegralSet W)
    (hf : F.IsHomogeneous d) (hn : ¬ Vanishes W F) :
    ∃ Y ∈ W, Full Y ∧ eval (delta Y) F ≠ 0 := by
  obtain ⟨Y,hY,i,hi⟩ := h.nonempty
  have hx : ¬ Vanishes W (X i) := fun hh => hi (by simpa using hh Y hY)
  have hp : ¬ Vanishes W (F * X i) :=
    fun hh => (h.prime hf (isHomogeneous_X _ _) hh).elim hn hx
  unfold Vanishes at hp
  push Not at hp
  obtain ⟨A, ha, he⟩ := hp
  rw [map_mul, eval_X, mul_ne_zero_iff] at he
  exact ⟨A, ha, ⟨i, he.2⟩, he.1⟩

open ProjectivePoint

theorem MaximalComponent.irreducible_points {V W : Set CFrame}
    (h : MaximalComponent W V) : IsIrreducible (points V W) := by
  constructor
  · obtain ⟨Y,hY,hfull⟩ := h.irreducible.nonempty
    exact ⟨⟨homogeneousAt Y, Y, h.subset hY, hfull, rfl⟩, Y,hY,hfull,rfl⟩
  intro U T hu ht h₁ h₂
  obtain ⟨x, ⟨Y,hY,-,hy⟩, hxu⟩ := h₁
  obtain ⟨y, ⟨Z,hZ,-,hz⟩, hyt⟩ := h₂
  obtain ⟨m,F,hf,hxF,hF⟩ := hu x hxu
  obtain ⟨n,G,hg,hyG,hG⟩ := ht y hyt
  have hp : ¬ Vanishes W (F * G) := by
    intro he
    exact (h.irreducible.prime hf hg he).elim
      (fun hv => (mem_basic_iff hy hf).mp hxF (hv Y hY))
      (fun hv => (mem_basic_iff hz hg).mp hyG (hv Z hZ))
  obtain ⟨A,ha,hr,hv⟩ := h.irreducible.good_nonzero (hf.mul hg) hp
  let z : ProjectivePoint V := ⟨homogeneousAt A, A, h.subset ha, hr, rfl⟩
  have hmem : z ∈ basic V (F * G) := (mem_basic_iff (Y := A) rfl (hf.mul hg)).mpr hv
  rw [basic_mul hf hg] at hmem
  exact ⟨z, ⟨A,ha,hr,rfl⟩, hF hmem.1, hG hmem.2⟩

theorem MaximalComponent.mem_components {V W : Set CFrame}
    (h : MaximalComponent W V) (hc : projClosure V = V) :
    points V W ∈ irreducibleComponents (ProjectivePoint V) := by
  refine ⟨h.irreducible_points, ?_⟩
  intro T ht hs
  have hsub : W ⊆ projClosure (reps T) := by
    intro Y hy d F hf hv
    by_contra hn
    obtain ⟨Z,hZ,hr,hz⟩ :=
      h.irreducible.good_nonzero hf (fun hF => hn (hF Y hy))
    let z : ProjectivePoint V := ⟨homogeneousAt Z, Z, h.subset hZ, hr, rfl⟩
    have hz' : z ∈ T := hs ⟨Z,hZ,hr,rfl⟩
    exact hz (hv Z ⟨h.subset hZ,hr,z,hz',rfl⟩)
  have hV : reps T ⊆ V := fun _ hY => hY.1
  have hi := h.maximal _ (projClosure_idem _) (reps_irreducible ht).closure hsub
    ((projClosure_min hV).trans hc.le)
  intro x hx
  obtain ⟨Y,hY,hr,he⟩ := x.represented
  exact ⟨Y, hi (subset_projClosure (reps T) ⟨hY,hr,x,hx,he⟩), hr, he⟩

end Boundary.Pivot.Plucker

#check @Boundary.Pivot.Plucker.MaximalComponent.mem_components
#print axioms Boundary.Pivot.Plucker.MaximalComponent.mem_components
