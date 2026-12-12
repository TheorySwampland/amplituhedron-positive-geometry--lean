import Boundary.NonNormal
import Boundary.Selection
import Boundary.AtlasChart

/-!
# The separate obstruction under the usual normality convention

Only the finite sign descriptions and the prescribed real boundary operation
are retained. No atlas, density of interior, or orientation is required.
A normal complex variety has integrally closed local rings in particular at
all real points of an affine chart. This test is not assumed by the A.1 proof.
-/

noncomputable section

namespace Boundary.Normal

open Boundary.Affine FourStep Pivot Filter Topology

attribute [local irreducible] Positive Matrix.det Matrix.inv normalized
set_option maxRecDepth 4096

def NormalOnReal (P : Variety Idx) : Prop := ∀ p, ¬ NonNormalAt P p

def NormalRequired : ℕ → Variety Idx → Set Coord → Prop
  | 0, P, _ => NormalOnReal P
  | n+1, P, S => FiniteSigns S ∧ NormalOnReal P ∧
      ∀ Q, Component P S Q → NormalRequired n Q (induced P S Q)

theorem normal_at_fourth {W : Window Idx} {S : Set Coord} (h : Orthant W walls S)
    (r₀ : NormalRequired 16 (ambient Idx) S) : NormalOnReal (W.face walls) := by
  have t := real_traces h
  have h₁ : dim (W.face first) = 15 := by
    rw [Window.dim_exact, show first.card = 1 by decide]
    norm_num [Idx, Fintype.card_prod]
  have h₂ : dim (W.face second) = 14 := by
    rw [Window.dim_exact, show second.card = 2 by decide]
    norm_num [Idx, Fintype.card_prod]
  have h₃ : dim (W.face third) = 13 := by
    rw [Window.dim_exact, show third.card = 3 by decide]
    norm_num [Idx, Fintype.card_prod]
  have r₁ : NormalRequired 15 (W.face first) (S₁ W S) := by
    apply r₀.2.2
    refine select_prime h h.start_in_closure (i := (0,3)) (by decide) (by decide) r₀.1
      (by rw [ambient_real]; exact Set.subset_univ _) (n := 16) ambient_dim ?_
    change dim (W.face first) + 1 = _
    rw [h₁]
    norm_num
  have r₂ : NormalRequired 14 (W.face second) (S₂ W S) := by
    apply r₁.2.2
    refine select_prime h t.one (i := (1,2)) (by decide) (by decide) r₁.1
      (fun _ hx => hx.1) (n := 15) h₁ ?_
    change dim (W.face second) + 1 = _
    rw [h₂]
    norm_num
  have r₃ : NormalRequired 13 (W.face third) (S₃ W S) := by
    apply r₂.2.2
    refine select_prime h t.two (i := (2,3)) (by decide) (by decide) r₂.1
      (fun _ hx => hx.1) (n := 14) h₂ ?_
    change dim (W.face third) + 1 = _
    rw [h₃]
    norm_num
  exact (r₃.2.2 _ (select_four h r₀.1 r₁.1 r₂.1 r₃.1).four).2.1

/-- A single chart test with the same actual image and the same real-part
convention as before. Normality is an extra hypothesis for this route. -/
def NormalTest (Z : Data) : Prop :=
  NormalRequired 16 (ambient Idx) (chartImage (k := 4) Z (headBlock Z) positions1278)

theorem normal_test_fails {Z : Data} (hZ : Positive Z)
    (hf : NonNormalAt ((physicalWindow hZ).face walls) referencePoint) : ¬ NormalTest Z := by
  intro h
  have he : chartImage (k := 4) Z (headBlock Z) positions1278 = region (normalized Z) :=
    Set.ext fun y => chartImage_1278 hZ y
  rw [NormalTest,he] at h
  exact normal_at_fourth (physical_orthant hZ) h referencePoint hf

theorem normal_failure_near :
    ∀ᶠ Z : Data in 𝓝 sample, Positive Z ∧ ¬ NormalTest Z :=
  open_non_normal.mono fun _ ⟨hp,h⟩ => ⟨hp, normal_test_fails hp h⟩

theorem normal_counterexample {U : Set Data} (ho : RealZariskiOpen U) (hn : U.Nonempty) :
    ∃ Z ∈ U, Positive Z ∧ ¬ NormalTest Z :=
  ho.meets hn normal_failure_near

theorem normal_failure : ¬ GenericPositive NormalTest := by
  rintro ⟨U,hu,hne,h⟩
  obtain ⟨Z,hz,hp,hf⟩ := normal_counterexample hu hne
  exact hf (h Z hz hp)

end Boundary.Normal
