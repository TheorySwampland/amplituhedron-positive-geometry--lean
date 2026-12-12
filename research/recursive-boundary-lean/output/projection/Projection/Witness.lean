import Projection.Face

/-!
# Four actual assignments in ordinary projective space

A single flag exhibits all the real and complex data. At its last step
the two open patches rule out a fixed manifold dimension of any value.
-/

noncomputable section

namespace Boundary.Projective

open Set Filter Topology Canonical

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

structure Flag (Z : Mat 10 8 ℝ) where
  X₁ : Set (CLine (Labels 4))
  S₁ : Set (RLine (Labels 4))
  X₂ : Set (CLine (Labels 4))
  S₂ : Set (RLine (Labels 4))
  X₃ : Set (CLine (Labels 4))
  S₃ : Set (RLine (Labels 4))
  X₄ : Set (CLine (Labels 4))
  S₄ : Set (RLine (Labels 4))
  initial : Face 16 (grass 4) (tree Z)
  start : Region 16 (grass 4) (tree Z)
  first : Step 15 (grass 4) (tree Z) X₁ S₁
  second : Step 14 X₁ S₁ X₂ S₂
  third : Step 13 X₂ S₂ X₃ S₃
  fourth : Step 12 X₃ S₃ X₄ S₄

variable {Z : Data}

def projectFlag (hz : Positive Z) (f : ABL.FullFlag Z) : Flag Z := by
  have h₀ := (tree_face hz).1
  have hs := (tree_face hz).2
  have h := h₀
  rw [← model_grass,tree_model hz] at h
  have h₁ := assigned_model h f.first
  have h₂ := assigned_model h₁.child f.second
  have h₃ := assigned_model h₂.child f.third
  have h₄ := assigned_model h₃.child f.fourth
  exact ⟨_,_,_,_,_,_,_,_,h₀,hs,by rw [← model_grass,tree_model hz];exact h₁,h₂,h₃,h₄⟩

theorem positive_flag (hz : Positive Z) : Nonempty (Flag Z) :=
  (ABL.full_flag hz).map (projectFlag hz)

theorem Flag.in_tree (f : Flag Z) : f.S₄ ⊆ tree Z :=
  f.fourth.strict.1.trans (f.third.strict.1.trans (f.second.strict.1.trans f.first.strict.1))

theorem Flag.sources (f : Flag Z) (hp : Positive Z) :
    ∀ x ∈ f.S₄, ∃ W : NonnegativePlane 4 10, mapPlane (Z := Z) (by decide) hp W = x := by
  intro x hx
  have ht := f.in_tree hx
  rw [tree_range (by decide) hp] at ht
  exact ht

theorem Flag.last_atlas (f : Flag Z) (ha : Atlases 16 (grass 4) (tree Z)) :
    atlas 12 f.X₄ f.S₄ :=
  (f.fourth.propagate (f.third.propagate (f.second.propagate (f.first.propagate ha)))).1

theorem Flag.impossible (f : Flag Z) (he : Patch (inside f.X₄ f.S₄) 8) :
    ∀ d : ℕ, ¬ atlas d f.X₄ f.S₄ :=
  he.incompatible f.fourth.child.patch (by decide)

theorem Flag.fails (f : Flag Z) (he : Patch (inside f.X₄ f.S₄) 8) :
    ¬ Atlases 16 (grass 4) (tree Z) :=
  fun h => f.impossible he 12 (f.last_atlas h)

def Witness (Z : Mat 10 8 ℝ) : Prop :=
  ∃ f : Flag Z, Patch (inside f.X₄ f.S₄) 8 ∧ Patch (inside f.X₄ f.S₄) 12 ∧
    (∀ d : ℕ, ¬ atlas d f.X₄ f.S₄) ∧
    (∀ x ∈ f.S₄, x ∈ tree Z ∧ x ∈ boundary f.X₃ f.S₃ ∧
      x ∈ closure (inside f.X₃ f.S₃) ∧ x ∈ closure (real f.X₃ \ f.S₃))

theorem witness_of_patch (f : Flag Z) (he : Patch (inside f.X₄ f.S₄) 8) : Witness Z :=
  ⟨f,he,f.fourth.child.patch,f.impossible he,
    fun _ hx => ⟨f.in_tree hx,f.fourth.reached hx,f.fourth.approach hx⟩⟩

theorem witness_of_failure (hz : Positive Z) (hf : ABL.FlagFailure Z) : Witness Z := by
  obtain ⟨f,ho⟩ := hf
  exact witness_of_patch (projectFlag hz f) (patch_model ho.eight)

theorem Witness.fails (h : Witness Z) :
    ¬ Atlases 16 (grass 4) (tree Z) ∧ ¬ Recursive 16 (grass 4) (tree Z) ∧
      ∀ normal : Bool, ¬ PositiveGeometry normal 16 (grass 4) (tree Z) := by
  obtain ⟨f,he,_⟩ := h
  have hn := f.fails he
  exact ⟨hn,fun h => hn h.atlases,fun _ h => hn h.recursive.atlases⟩

theorem witnesses_near : ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ Witness Z :=
  ABL.flags_near.mono fun _ h => ⟨h.1,witness_of_failure h.1 h.2⟩

theorem open_witnesses :
    ∃ V : Set (Mat 10 8 ℝ), IsOpen V ∧ sample ∈ V ∧
      ∀ Z ∈ V, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) ∧ Witness Z := by
  obtain ⟨V,hV,ho,hs⟩ := eventually_nhds_iff.mp witnesses_near
  exact ⟨V,ho,hs,hV⟩

theorem witness_in_every_open {U : Set (Mat 10 8 ℝ)} (ho : RealZariskiOpen U)
    (hn : U.Nonempty) :
    ∃ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) ∧ Witness Z :=
  ho.meets hn witnesses_near

theorem no_fixed_dimension :
    ¬ ∃ U : Set (Mat 10 8 ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
      ∀ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) →
        ∀ f : Flag Z, ∃ d : ℕ, atlas d f.X₄ f.S₄ := by
  rintro ⟨U,ho,hn,h⟩
  obtain ⟨Z,hz,hp,f,_,_,hbad,_⟩ := witness_in_every_open ho hn
  obtain ⟨d,hd⟩ := h Z hz hp f
  exact hbad d hd

end Boundary.Projective
