import Projection.Normal.Patch
import Projection.Witness

/-!
# The independent obstruction from A.2 in the original projective spaces

Keep only the coordinate-ring normality predicate and its propagation.
No atlas is required in this test. On the same flag the real obstruction
is also recorded, independently of whether normality is imposed.
-/

noncomputable section

namespace Boundary.Normal

open Set Filter Topology Projective Canonical Pivot

attribute [local irreducible] Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

variable {ι : Type}

def AllNormal : ℕ → Set (CLine ι) → Set (RLine ι) → Prop
  | 0, X, _ => Canonical.Normal X
  | n+1, X, S => Canonical.Normal X ∧
      ∀ Y, divisor X S Y n → AllNormal n Y (piece X S Y)

theorem propagate {X Y : Set (CLine ι)} {S T : Set (RLine ι)} {n : ℕ}
    (h : Step n X S Y T) (hn : AllNormal (n+1) X S) : AllNormal n Y T :=
  h.assigned.symm ▸ hn.2 Y h.component

theorem necessary [Fintype ι] {X : Set (CLine ι)} {S : Set (RLine ι)} {n : ℕ}
    (h : PositiveGeometry true n X S) : AllNormal n X S := by
  induction n generalizing X S with
  | zero =>
    obtain ⟨_,_,hg⟩ := h
    exact hg.geometry.normality rfl
  | succ n ih =>
    obtain ⟨_,_,hg⟩ := h
    refine ⟨hg.geometry.normality rfl,fun Y hy => ?_⟩
    obtain ⟨b,e,_,hc,_⟩ := hg.child hy
    exact ih ⟨b,form e,hc⟩

variable {Z : Data}

def Failure (Z : Mat 10 8 ℝ) : Prop :=
  ∃ f : Projective.Flag Z, BadPatch f.X₄ f.S₄

theorem Failure.witness (h : Failure Z) : Witness Z := by
  obtain ⟨f,hb⟩ := h
  exact witness_of_patch f hb.eight

theorem Failure.not_normal (h : Failure Z) :
    ¬ AllNormal 16 (grass 4) (tree Z) := by
  obtain ⟨f,hb⟩ := h
  intro hn
  have ht := propagate f.fourth
    (propagate f.third (propagate f.second (propagate f.first hn)))
  exact hb.not_normal ht.1

theorem Failure.both (h : Failure Z) :
    ¬ AllNormal 16 (grass 4) (tree Z) ∧ ¬ Atlases 16 (grass 4) (tree Z) ∧
    ¬ Recursive 16 (grass 4) (tree Z) ∧
      ∀ normal : Bool, ¬ PositiveGeometry normal 16 (grass 4) (tree Z) :=
  ⟨h.not_normal,h.witness.fails⟩

theorem failure_of_data (hz : Positive Z)
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) : Failure Z := by
  obtain ⟨f,_,h₄⟩ := ABL.traced_flag hz
  exact ⟨projectFlag hz f,fourth_patch hz h₄ ho hc⟩

theorem near : ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ Failure Z :=
  eventually_bothData.mono fun _ h => ⟨h.1,failure_of_data h.1 h.2.1 h.2.2⟩

theorem open_family :
    ∃ V : Set (Mat 10 8 ℝ), IsOpen V ∧ sample ∈ V ∧
      ∀ Z ∈ V, Positive Z ∧ ∃ f : Projective.Flag Z,
        BadPatch f.X₄ f.S₄ ∧ ¬ Canonical.Normal f.X₄ ∧
          Patch (inside f.X₄ f.S₄) 8 ∧ Patch (inside f.X₄ f.S₄) 12 ∧
            ∀ d : ℕ, ¬ atlas d f.X₄ f.S₄ := by
  obtain ⟨V,hV,hopen,hmem⟩ := eventually_nhds_iff.mp near
  refine ⟨V,hopen,hmem,fun Z hz => ?_⟩
  obtain ⟨hp,f,hb⟩ := hV Z hz
  exact ⟨hp,f,hb,hb.not_normal,hb.eight,f.fourth.child.patch,f.impossible hb.eight⟩

theorem in_every_open {U : Set (Mat 10 8 ℝ)} (hu : RealZariskiOpen U) (hn : U.Nonempty) :
    ∃ Z ∈ U, (∀ s : Fin 8 → Fin 10, StrictMono s → 0 < (Z.submatrix s id).det) ∧
      Failure Z ∧ ¬ AllNormal 16 (grass 4) (tree Z) ∧ ¬ Atlases 16 (grass 4) (tree Z) ∧
        ¬ Recursive 16 (grass 4) (tree Z) ∧
          ∀ normal : Bool, ¬ PositiveGeometry normal 16 (grass 4) (tree Z) := by
  obtain ⟨Z,hz,hp,hf⟩ := hu.meets hn near
  exact ⟨Z,hz,hp,hf,hf.both⟩

theorem no_normal_family :
    ¬ ∀ k n : ℕ, 1 ≤ k → k + 4 ≤ n →
      ∃ U : Set (Mat n (k + 4) ℝ), RealZariskiOpen U ∧ U.Nonempty ∧
        ∀ Z ∈ U, (∀ s : Fin (k + 4) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) →
          AllNormal (4 * k) (grass k) (tree Z) := by
  intro h
  obtain ⟨U,hu,hn,hg⟩ := h 4 10 (by decide) (by decide)
  obtain ⟨Z,hz,hp,_,hf,_⟩ := in_every_open hu hn
  exact hf (hg Z hz hp)

end Boundary.Normal
