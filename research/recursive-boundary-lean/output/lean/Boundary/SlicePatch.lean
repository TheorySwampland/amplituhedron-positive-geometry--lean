import Boundary.Affine
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Coordinates on a relative open patch of a slice

A partial homeomorphism on an ambient Euclidean space can describe a real
locus by freezing selected coordinates. The unfrozen coordinates then give
an actual homeomorphism of a relatively open patch onto a Euclidean open set.
-/

noncomputable section

open Set

namespace Boundary.SlicePatch

open Affine

variable {ι : Type} [DecidableEq ι] {J : Finset ι} {n : ℕ}
variable (b : Point ι) (e : Fin n ≃ {i : ι // i ∉ J})

def takeFree (x : Point ι) : Fin n → ℝ := fun k => x (e k).1

def restore (t : Fin n → ℝ) : Point ι := fun i =>
  if h : i ∈ J then b i else t (e.symm ⟨i, h⟩)

theorem continuous_takeFree : Continuous (takeFree e) :=
  continuous_pi fun k => continuous_apply (e k).1

theorem continuous_restore : Continuous (restore b e) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ J
  · simp only [restore, dif_pos hi]
    exact continuous_const
  · simp only [restore, dif_neg hi]
    exact continuous_apply _

theorem takeFree_restore (t : Fin n → ℝ) : takeFree e (restore b e t) = t := by
  funext k
  simp only [takeFree, restore, dif_neg (e k).2, Subtype.coe_eta, Equiv.symm_apply_apply]

theorem restore_takeFree {x : Point ι} (hx : ∀ i ∈ J, x i = b i) :
    restore b e (takeFree e x) = x := by
  funext i
  by_cases hi : i ∈ J
  · rw [restore, dif_pos hi, hx i hi]
  · simp only [restore, dif_neg hi, takeFree, Equiv.apply_symm_apply]

include e in
/-- The conclusion includes membership of the image of the base point and
the open model set. The set `M` can be the interior relative to the entire
real locus of a recursive component. -/
theorem exists_patch (f : OpenPartialHomeomorph (Point ι) (Point ι))
    {D M : Set (Point ι)} (ho : IsOpen D) (hb : b ∈ D) (hd : D ⊆ f.source)
    (h : ∀ y ∈ f.target, f.symm y ∈ D →
      (y ∈ M ↔ ∀ i ∈ J, f.symm y i = b i)) :
    f b ∈ M ∧ ∃ U : Set (Point ι), IsOpen U ∧ f b ∈ U ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧
        Nonempty ((M ∩ U : Set (Point ι)) ≃ₜ V) := by
  let U := f.target ∩ f.symm ⁻¹' D
  let V := restore b e ⁻¹' D
  let X : Set (Point ι) := M ∩ U
  have hU (x : Point ι) (hx : x ∈ D) : f x ∈ U := by
    refine ⟨f.map_source (hd hx), ?_⟩
    change f.symm (f x) ∈ D
    rwa [f.left_inv (hd hx)]
  have hM (x : Point ι) (hx : x ∈ D) (hj : ∀ i ∈ J, x i = b i) : f x ∈ M := by
    apply (h _ (hU x hx).1 (hU x hx).2).mpr
    rwa [f.left_inv (hd hx)]
  have hrestore (y : X) : restore b e (takeFree e (f.symm y.1)) = f.symm y.1 :=
    restore_takeFree b e ((h y.1 y.2.2.1 y.2.2.2).mp y.2.1)
  have hv (t : V) : restore b e t.1 ∈ D := t.2
  have hback (t : V) : f (restore b e t.1) ∈ M ∩ U := by
    refine ⟨hM _ (hv t) ?_, hU _ (hv t)⟩
    intro i hi
    rw [restore, dif_pos hi]
  have hfree (y : X) : takeFree e (f.symm y.1) ∈ V := by
    change restore b e (takeFree e (f.symm y.1)) ∈ D
    rw [hrestore y]
    exact y.2.2.2
  have hcont : Continuous fun y : X => f.symm y.1 :=
    f.continuousOn_symm.comp_continuous continuous_subtypeVal (fun y => y.2.2.1)
  have hcont' : Continuous fun t : V => f (restore b e t.1) :=
    f.continuousOn.comp_continuous ((continuous_restore b e).comp continuous_subtypeVal)
      (fun t => hd (hv t))
  have hV : takeFree e b ∈ V := by
    change restore b e (takeFree e b) ∈ D
    rwa [restore_takeFree b e (x := b) (fun _ _ => rfl)]
  refine ⟨hM b hb (fun _ _ => rfl), U, f.isOpen_inter_preimage_symm ho, hU b hb, V,
    ho.preimage (continuous_restore b e), ⟨takeFree e b, hV⟩, ⟨?_⟩⟩
  exact {
    toFun := fun y => ⟨takeFree e (f.symm y.1), hfree y⟩
    invFun := fun t => ⟨f (restore b e t.1), hback t⟩
    left_inv := fun y => Subtype.ext <| (congrArg f (hrestore y)).trans (f.right_inv y.2.2.1)
    right_inv := fun t => Subtype.ext <|
      (congrArg (takeFree e) (f.left_inv (hd (hv t)))).trans (takeFree_restore b e t.1)
    continuous_toFun := ((continuous_takeFree e).comp hcont).subtype_mk _
    continuous_invFun := hcont'.subtype_mk _
  }

end Boundary.SlicePatch
