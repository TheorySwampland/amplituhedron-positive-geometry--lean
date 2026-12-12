/-
Adapted from the PaperLib contributors, Google DeepMind formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, under Apache 2.0.
See PaperLib/LICENSE and PaperLib/Topology/BorsukUlam/ORIGIN.
Modified by Lacia. This file gathers only the sign, sphere, inclusion
and pole lemmas needed by the cubical parity proof. It omits the
equivariant homotopy and integer-unit comparison layers.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-- Every non-identity element of `Multiplicative (ZMod 2)` equals the generator
`Multiplicative.ofAdd 1`. -/
lemma eq_ofAdd_one_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    g = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert g hg
  decide

namespace SignCharacter

/-- The integer sign character on `Multiplicative (ZMod 2)` sending `1` to `1` and any
non-identity element to `-1`. -/
def zmod2SignInt (g : Multiplicative (ZMod 2)) : ℤ :=
  if g = 1 then 1 else -1

/-- Definitional formula for `SignCharacter.zmod2SignInt`. -/
lemma zmod2SignInt_def (g : Multiplicative (ZMod 2)) :
    zmod2SignInt g = if g = 1 then 1 else -1 :=
  rfl

/-- Evaluating `SignCharacter.zmod2SignInt` at the identity element `1` gives `1`. -/
@[simp, grind =]
lemma zmod2SignInt_one : zmod2SignInt 1 = 1 :=
  rfl

/-- Evaluating `SignCharacter.zmod2SignInt` at any non-identity element gives `-1`. -/
lemma zmod2SignInt_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    zmod2SignInt g = -1 := by
  simp [zmod2SignInt, hg]

/-- Evaluating `SignCharacter.zmod2SignInt` at `Multiplicative.ofAdd 1` gives `-1`. -/
@[simp, grind =]
lemma zmod2SignInt_gen : zmod2SignInt (Multiplicative.ofAdd (1 : ZMod 2)) = -1 :=
  rfl

/-- The integer sign character `SignCharacter.zmod2SignInt` is multiplicative. -/
lemma zmod2SignInt_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmod2SignInt (g₁ * g₂) = zmod2SignInt g₁ * zmod2SignInt g₂ := by
  revert g₁ g₂
  decide

/-- The square of `SignCharacter.zmod2SignInt g` equals `1` for every `g`. -/
@[simp, grind =]
lemma zmod2SignInt_sq (g : Multiplicative (ZMod 2)) :
    zmod2SignInt g ^ 2 = 1 := by
  revert g
  decide

/-- The integer absolute value of `SignCharacter.zmod2SignInt g` equals `1` for every `g`. -/
@[simp, grind =]
lemma abs_zmod2SignInt (g : Multiplicative (ZMod 2)) :
    |zmod2SignInt g| = 1 := by
  revert g
  decide

/-- The integer sign character `SignCharacter.zmod2SignInt` is injective. -/
lemma zmod2SignInt_injective : Function.Injective zmod2SignInt := by
  intro g₁ g₂
  revert g₁ g₂
  decide

end SignCharacter

/-- The real sign character on `Multiplicative (ZMod 2)` sending `1` to `1` and the generator to
`-1`. -/
def zmod2Sign (g : Multiplicative (ZMod 2)) : ℝ :=
  (SignCharacter.zmod2SignInt g : ℝ)

namespace SignCharacter

/-- Definitional coercion formula for `zmod2Sign` in terms of `SignCharacter.zmod2SignInt`. -/
lemma zmod2Sign_def (g : Multiplicative (ZMod 2)) :
    zmod2Sign g = (zmod2SignInt g : ℝ) :=
  rfl

/-- Evaluating `zmod2Sign` at the identity element `1` gives `1`. -/
@[simp, grind =]
lemma zmod2Sign_one : zmod2Sign 1 = 1 := by
  simp [zmod2Sign]

/-- Evaluating `zmod2Sign` at any non-identity element gives `-1`. -/
lemma zmod2Sign_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    zmod2Sign g = -1 := by
  simp [zmod2Sign, zmod2SignInt_of_ne_one hg]

end SignCharacter

/-- Evaluating `zmod2Sign` at the generator `Multiplicative.ofAdd 1` gives `-1`. -/
@[simp, grind =]
lemma zmod2Sign_gen : zmod2Sign (Multiplicative.ofAdd (1 : ZMod 2)) = -1 :=
  SignCharacter.zmod2Sign_of_ne_one (by decide)

/-- The real sign character `zmod2Sign` is multiplicative. -/
lemma zmod2Sign_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmod2Sign (g₁ * g₂) = zmod2Sign g₁ * zmod2Sign g₂ := by
  simp [zmod2Sign, SignCharacter.zmod2SignInt_mul]

/-- The square of `zmod2Sign g` equals `1` for every `g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma zmod2Sign_sq (g : Multiplicative (ZMod 2)) :
    zmod2Sign g ^ 2 = 1 := by
  simp [zmod2Sign, ← Int.cast_pow]

/-- The absolute value of `zmod2Sign g` equals `1` for every `g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma abs_zmod2Sign (g : Multiplicative (ZMod 2)) :
    |zmod2Sign g| = 1 := by
  rcases eq_or_ne g 1 with rfl | hg
  · simp
  · simp [SignCharacter.zmod2Sign_of_ne_one hg]

/-- `AntipodalSphere n` is the unit Euclidean sphere $S^{n-1} \subset \mathbb{R}^n$
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) equipped with the antipodal action of
`Multiplicative (ZMod 2)`. -/
def AntipodalSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

lemma antipodalSphere_def (n : ℕ) :
    AntipodalSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  rfl

namespace AntipodalSphere

export SignCharacter (zmod2Sign_one zmod2Sign_of_ne_one)

variable {n : ℕ}

/-- `AntipodalSphere n` carries the subspace topology induced from `EuclideanSpace ℝ (Fin n)`. -/
instance instTopologicalSpace : TopologicalSpace (AntipodalSphere n) :=
  instTopologicalSpaceSubtype

/-- The unit Euclidean sphere `AntipodalSphere n` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceSubtype : T2Space (AntipodalSphere n) :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- The unit Euclidean sphere `AntipodalSphere n` is a compact topological space. -/
instance instCompactSpaceSubtype : CompactSpace (AntipodalSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- `AntipodalSphere n` coerces into the ambient space `EuclideanSpace ℝ (Fin n)`. -/
instance instCoe : CoeOut (AntipodalSphere n) (EuclideanSpace ℝ (Fin n)) where
  coe x := x.1

/-- The canonical inclusion from `AntipodalSphere n` into `EuclideanSpace ℝ (Fin n)` is
continuous. -/
lemma continuous_val : Continuous (fun x : AntipodalSphere n ↦ x.1) :=
  continuous_subtype_val

/-- Two points of `AntipodalSphere n` are equal if their coordinates in
`EuclideanSpace ℝ (Fin n)` are equal. -/
@[ext]
lemma ext {x y : AntipodalSphere n} (h : ∀ i : Fin n, x.1 i = y.1 i) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- A vector `v : EuclideanSpace ℝ (Fin n)` belongs to the unit sphere if and only if
`∑ i : Fin n, (v i) ^ 2 = 1`. -/
lemma mem_sphere_iff_sum_sq (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ∑ i : Fin n, (v i) ^ 2 = 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow]

/-- Every `x : AntipodalSphere n` has `‖x.1‖ = 1`. -/
@[simp, grind =]
lemma norm_val (x : AntipodalSphere n) : ‖x.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

/-- Every `x : AntipodalSphere n` satisfies `∑ i : Fin n, (x.1 i) ^ 2 = 1`. -/
lemma sum_sq_val (x : AntipodalSphere n) : ∑ i : Fin n, (x.1 i) ^ 2 = 1 :=
  (mem_sphere_iff_sum_sq x.1).mp x.2

/-- Each coordinate of `x : AntipodalSphere n` satisfies `(x.1 i) ^ 2 ≤ 1`. -/
lemma sq_apply_le_one (x : AntipodalSphere n) (i : Fin n) : (x.1 i) ^ 2 ≤ 1 := by
  calc
    (x.1 i) ^ 2 ≤ ∑ j : Fin n, (x.1 j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.1 j)) (Finset.mem_univ i)
    _ = 1 := sum_sq_val x

/-- Each coordinate of `x : AntipodalSphere n` satisfies `|x.1 i| ≤ 1`. -/
lemma abs_apply_le_one (x : AntipodalSphere n) (i : Fin n) : |x.1 i| ≤ 1 :=
  (sq_le_one_iff_abs_le_one (x.1 i)).mp (sq_apply_le_one x i)

/-- `Multiplicative (ZMod 2)` acts on `AntipodalSphere n` via multiplication by `zmod2Sign g`. -/
instance instSMul : SMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  smul g x :=
    ⟨zmod2Sign g • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_zmod2Sign,
        norm_val, mul_one]⟩

/-- The underlying vector of `g • x` in `EuclideanSpace ℝ (Fin n)` is `zmod2Sign g • x.1`. -/
@[simp, grind =]
lemma val_smul (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) :
    (g • x).1 = zmod2Sign g • x.1 :=
  rfl

/-- Coordinate `i` of `g • x` on `AntipodalSphere n` equals `zmod2Sign g * x.1 i`. -/
@[simp, grind =]
lemma val_smul_apply (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) (i : Fin n) :
    (g • x).1 i = zmod2Sign g * x.1 i :=
  rfl

/-- `Multiplicative (ZMod 2)` forms a `MulAction` on `AntipodalSphere n` via the antipodal sign
action. -/
instance instMulAction : MulAction (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  one_smul x := by
    ext i
    simp
  mul_smul g₁ g₂ x := by
    ext i
    simp [zmod2Sign_mul, mul_assoc]

/-- For each `g : Multiplicative (ZMod 2)`, the antipodal action `fun u ↦ g • u` on
`AntipodalSphere n` is continuous. -/
lemma continuous_const_smul_antipodalSphere (g : Multiplicative (ZMod 2)) :
    Continuous (fun u : AntipodalSphere n ↦ g • u) :=
  Continuous.subtype_mk ((continuous_const (y := zmod2Sign g)).smul continuous_val) _

/-- The antipodal `Multiplicative (ZMod 2)`-action on `AntipodalSphere n` is continuous in the
second variable. -/
instance instContinuousConstSMul :
    ContinuousConstSMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  continuous_const_smul := continuous_const_smul_antipodalSphere

/-- `euclideanCons a u` prepends a head coordinate `a : ℝ` to a vector
`u : EuclideanSpace ℝ (Fin n)` to form a vector in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def euclideanCons (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons a u.ofLp)

lemma euclideanCons_def (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    euclideanCons a u = WithLp.toLp 2 (Fin.cons a u.ofLp) :=
  rfl

/-- Evaluating `euclideanCons a u` at coordinate `0` returns the head coordinate `a`. -/
@[simp, grind =]
lemma euclideanCons_zero (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    euclideanCons a u 0 = a :=
  rfl

/-- Evaluating `euclideanCons a u` at coordinate `i.succ` returns `u i`. -/
@[simp, grind =]
lemma euclideanCons_succ (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanCons a u i.succ = u i :=
  rfl

/-- The sum of squares of the coordinates of `euclideanCons a u` equals `a ^ 2` plus the sum of
squares of the coordinates of `u`. -/
lemma sum_sq_euclideanCons (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin (n + 1), (euclideanCons a u i) ^ 2 = a ^ 2 + ∑ i : Fin n, (u i) ^ 2 :=
  Fin.sum_univ_succ fun i ↦ (euclideanCons a u i) ^ 2

/-- If `f` and `g` are continuous, then `fun x ↦ euclideanCons (f x) (g x)` is continuous. -/
lemma continuous_euclideanCons {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    {g : α → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ euclideanCons (f x) (g x)) := by
  rw [← (EuclideanSpace.equiv (Fin (n + 1)) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact hf
  · exact (EuclideanSpace.proj j).continuous.comp hg

/-- `euclideanTail y` extracts the tail `(y 1, ..., y n)` of a vector
`y : EuclideanSpace ℝ (Fin (n + 1))`. -/
def euclideanTail (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ y i.succ)

lemma euclideanTail_def (y : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanTail y = WithLp.toLp 2 (fun i : Fin n ↦ y i.succ) :=
  rfl

/-- Evaluating `euclideanTail y` at coordinate `i` returns `y i.succ`. -/
@[simp, grind =]
lemma euclideanTail_apply (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    euclideanTail y i = y i.succ :=
  rfl

/-- The sphere $S^{-1} = \mathrm{AntipodalSphere}\ 0 \subset \mathbb{R}^0$ is empty. -/
instance instIsEmptyZero : IsEmpty (AntipodalSphere 0) := by
  refine ⟨fun x ↦ ?_⟩
  have h := sum_sq_val x
  simp at h

variable (n) in
/-- `sphereInlFun n` is the equatorial inclusion `AntipodalSphere n → AntipodalSphere (n + 1)`
prepending `0` at the head coordinate (`u ↦ (0, u)`). -/
def sphereInlFun (u : AntipodalSphere n) : AntipodalSphere (n + 1) :=
  ⟨euclideanCons 0 u.1, by
    rw [mem_sphere_iff_sum_sq, sum_sq_euclideanCons, sum_sq_val]
    ring⟩

lemma sphereInlFun_def (u : AntipodalSphere n) : (sphereInlFun n u).1 = euclideanCons 0 u.1 := rfl

/-- The head coordinate of `sphereInlFun n u` is `0`. -/
@[simp, grind =]
lemma sphereInlFun_zero (u : AntipodalSphere n) : (sphereInlFun n u).1 0 = 0 := rfl

/-- The successor coordinate `i.succ` of `sphereInlFun n u` is `u.1 i`. -/
@[simp, grind =]
lemma sphereInlFun_succ (u : AntipodalSphere n) (i : Fin n) :
    (sphereInlFun n u).1 i.succ = u.1 i := rfl

variable (n) in
/-- `sphereInlFun n` is continuous. -/
lemma continuous_sphereInlFun : Continuous (sphereInlFun n) :=
  (continuous_euclideanCons continuous_const continuous_val).subtype_mk _

/-- `sphereInlFun n` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma sphereInlFun_smul (g : Multiplicative (ZMod 2)) (u : AntipodalSphere n) :
    sphereInlFun n (g • u) = g • sphereInlFun n u := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [sphereInlFun_zero, val_smul_apply, mul_zero]
  · simp only [sphereInlFun_succ, val_smul_apply]

variable (n) in
/-- `sphereInrFun n` is the polar inclusion `Multiplicative (ZMod 2) → AntipodalSphere (n + 1)`
sending `g` to `(zmod2Sign g, 0)`. -/
def sphereInrFun (g : Multiplicative (ZMod 2)) : AntipodalSphere (n + 1) :=
  ⟨euclideanCons (zmod2Sign g) 0, by
    rw [mem_sphere_iff_sum_sq, sum_sq_euclideanCons, zmod2Sign_sq]
    simp⟩

lemma sphereInrFun_def (g : Multiplicative (ZMod 2)) :
    (sphereInrFun n g).1 = euclideanCons (zmod2Sign g) 0 := rfl

/-- The head coordinate of `sphereInrFun n g` is `zmod2Sign g`. -/
@[simp, grind =]
lemma sphereInrFun_zero (g : Multiplicative (ZMod 2)) :
    (sphereInrFun n g).1 0 = zmod2Sign g := rfl

/-- The successor coordinate `i.succ` of `sphereInrFun n g` is `0`. -/
@[simp, grind =]
lemma sphereInrFun_succ (g : Multiplicative (ZMod 2)) (i : Fin n) :
    (sphereInrFun n g).1 i.succ = 0 := rfl

variable (n) in
/-- `northPole n` is the north pole `(1, 0, ..., 0) ∈ AntipodalSphere (n + 1)`. -/
def northPole : AntipodalSphere (n + 1) :=
  sphereInrFun n 1

variable (n) in
lemma northPole_def : northPole n = sphereInrFun n 1 := rfl

/-- The head coordinate of `northPole n` is `1`. -/
@[simp, grind =]
lemma northPole_zero : (northPole n).1 0 = 1 := zmod2Sign_one

/-- Every successor coordinate of `northPole n` is `0`. -/
@[simp, grind =]
lemma northPole_succ (i : Fin n) : (northPole n).1 i.succ = 0 := rfl


end AntipodalSphere

/-- There is no map $S^0 \to S^{-1}$ (`AntipodalSphere 1 → AntipodalSphere 0`) because $S^0$ is
nonempty while $S^{-1}$ is empty. -/
theorem no_antipodal_map_sphere_one_to_zero (f : AntipodalSphere 1 → AntipodalSphere 0) :
    False :=
  isEmptyElim (f (AntipodalSphere.northPole 0))
