import Projection.Oriented

/-!
# The induced boundary orientation of ABL Appendix A.1

Use a half-space parametrization with the nonnegative coordinate last.
The orientation test is local and imposed wherever such a chart is
available. This does not restrict the real interior to smooth points
of the complex variety or delete points without a collar.
-/

noncomputable section

namespace Boundary.Canonical

open Set Filter Topology Projective

variable {d : ℕ} {ι : Type} [Fintype ι]

def face {K : Type} [Zero K] (u : Parameter K d) : Parameter K (d+1) :=
  Fin.snoc (α := fun _ => K) u 0

@[simp] theorem face_last {K : Type} [Zero K] (u : Parameter K d) :
    face u (Fin.last d) = 0 := Fin.snoc_last _ _

@[simp] theorem face_zero (K : Type) [Zero K] (d : ℕ) :
    face (0 : Parameter K d) = 0 := by
  funext i
  cases i using Fin.lastCases <;> simp [face]

def half (U : Set (Parameter ℝ (d+1))) := {u ∈ U | 0 ≤ u (Fin.last d)}

def innerSide (d : ℕ) := {u : Parameter ℝ (d+1) | 0 < u (Fin.last d)}

/-- An open half-space chart of the real region centered on this boundary
component. The flat face parametrizes a relatively open subset of the
child interior. The last coordinate points inward. -/
structure Collar (d : ℕ) (X : Set (CLine ι)) (S : Set (RLine ι))
    (Y : Set (CLine ι)) (T : Set (RLine ι)) where
  U : Set (Parameter ℝ (d+1))
  isOpen : IsOpen U
  center : 0 ∈ U
  param : Parameter ℝ (d+1) → RLine ι
  smooth : ∀ u ∈ U, ImmersionAt param u
  region : MapsTo param (half U) S
  chart : IsOpenEmbedding (region.restrict param (half U) S)
  positive : MapsTo param (U ∩ innerSide d) (inside X S)
  on_boundary : MapsTo (param ∘ face) (face ⁻¹' U) (boundary X S)
  on_child : MapsTo (param ∘ face) (face ⁻¹' U) (inside Y T)
  flat : IsOpenEmbedding (on_child.restrict (param ∘ face) (face ⁻¹' U) (inside Y T))

variable {X Y : Set (CLine ι)} {S T : Set (RLine ι)}

/-- When the ambient chart sign near the face is ε, the ordered first d
coordinates induce the same sign on that face. At d = 0 this is a signed
point. -/
def Induced (o : Oriented (d+1) (inside X S)) (b : Oriented d (inside Y T)) : Prop :=
  ∀ c : Collar d X S Y T, ∃ ε : ℤˣ,
    (∀ᶠ u in 𝓝[innerSide d] 0, HasSign o c.param u ε) ∧ HasSign b (c.param ∘ face) 0 ε

theorem HasSign.reverse {M : Set (RLine ι)} {o : Oriented d M}
    {g : Parameter ℝ d → RLine ι} {u : Parameter ℝ d} {ε : ℤˣ}
    (h : HasSign o g u ε) : HasSign o.reverse g u (-ε) := by
  obtain ⟨hn,hm,hs⟩ := h
  refine ⟨hn,hm,fun p hp => ?_⟩
  obtain ⟨hc,ht⟩ := hs p hp
  refine ⟨hc,?_⟩
  rw [Oriented.reverse_chartSign,show inChart o.reverse p g = inChart o p g from rfl]
  simpa only [Units.val_neg,Int.cast_neg,neg_mul_neg] using ht

theorem Induced.reverse {o : Oriented (d+1) (inside X S)} {b : Oriented d (inside Y T)}
    (h : Induced o b) : Induced o.reverse b.reverse := by
  intro c
  obtain ⟨ε,ho,hb⟩ := h c
  exact ⟨-ε,ho.mono fun _ hu => hu.reverse,hb.reverse⟩

end Boundary.Canonical
