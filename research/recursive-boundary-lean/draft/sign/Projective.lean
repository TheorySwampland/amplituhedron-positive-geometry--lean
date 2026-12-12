import Boundary.Sign
import Boundary.Necessary
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Restriction of ABL homogeneous sign conditions to a polynomial chart

An inequality of odd degree may change sign under negative real rescaling.
The same nonzero scalar is therefore used for every condition in one clause.
-/

noncomputable section

namespace Boundary.Affine

open MvPolynomial

variable {ι κ : Type}

/-- A list of homogeneous equations and homogeneous strict inequalities for
each of finitely many clauses. Different polynomials may have different degrees. -/
def HomogeneousUnion (T : Set (Point κ)) : Prop :=
  ∃ L : Finset (Finset (MvPolynomial κ ℝ) × Finset (MvPolynomial κ ℝ)),
    (∀ a ∈ L, ∀ p ∈ a.1 ∪ a.2, ∃ d, p.IsHomogeneous d) ∧
    ∀ x, x ∈ T ↔ ∃ a ∈ L, (∀ p ∈ a.1, eval x p = 0) ∧ (∀ p ∈ a.2, 0 < eval x p)

/-- Pull back the image of nonzero cone representatives along a coordinate
system whose section is a vector of polynomials, e.g. Plücker minors. -/
theorem HomogeneousUnion.finiteSigns_chart [Finite κ] {T : Set (Point κ)}
    (h : HomogeneousUnion T) (v : Point ι → Point κ)
    (hp : ∀ j, ∃ p : MvPolynomial ι ℝ, ∀ x, v x j = eval x p) :
    FiniteSigns {x | ∃ c : ℝ, c ≠ 0 ∧ c • v x ≠ 0 ∧ c • v x ∈ T} := by
  classical
  letI := Fintype.ofFinite κ
  choose g hg using hp
  obtain ⟨L, hh, hL⟩ := h
  let F := L.biUnion fun a => a.1 ∪ a.2
  let G := (F.image fun p => aeval g p) ∪ Finset.univ.image g
  have he (x : Point ι) (p : MvPolynomial κ ℝ) : eval x (aeval g p) = eval (v x) p := by
    have hv : v x = fun j => eval x (g j) := funext fun j => hg j x
    rw [hv]
    exact comp_aeval_apply g (aeval x) p
  have transfer {x y : Point ι}
      (hxy : ∀ p ∈ G, (0 < eval x p ↔ 0 < eval y p) ∧ (eval x p < 0 ↔ eval y p < 0))
      {c : ℝ} (hc : c ≠ 0) (hne : c • v x ≠ 0) (hcT : c • v x ∈ T) :
      c • v y ≠ 0 ∧ c • v y ∈ T := by
    constructor
    · refine smul_ne_zero hc ?_
      intro hy
      apply hne
      have hx : v x = 0 := by
        funext j
        have hj := hxy (g j) (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_univ _, rfl⟩))
        rw [← hg j x, ← hg j y, hy, Pi.zero_apply] at hj
        exact le_antisymm (not_lt.mp fun hb => lt_irrefl _ (hj.1.mp hb))
          (not_lt.mp fun hb => lt_irrefl _ (hj.2.mp hb))
      rw [hx, smul_zero]
    obtain ⟨a, ha, hz, hpos⟩ := (hL _).mp hcT
    have sameSign (p) (h : p ∈ a.1 ∪ a.2) :
        (0 < eval (c • v x) p ↔ 0 < eval (c • v y) p) ∧
        (eval (c • v x) p < 0 ↔ eval (c • v y) p < 0) := by
      obtain ⟨d, hd⟩ := hh a ha p h
      have hF : p ∈ F := Finset.mem_biUnion.mpr ⟨a, ha, h⟩
      have hG := hxy (aeval g p) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hF, rfl⟩))
      simp only [he] at hG
      simp only [hd.eval_smul, mul_pos_iff, mul_neg_iff, hG.1, hG.2, iff_self, and_self]
    refine (hL _).mpr ⟨a, ha, fun p hp => ?_, fun p hp => ?_⟩
    · have hsgn := sameSign p (Finset.mem_union_left _ hp)
      have h0 := hz p hp
      exact le_antisymm (not_lt.mp fun h => (hsgn.1.mpr h).ne h0.symm)
        (not_lt.mp fun h => (hsgn.2.mpr h).ne h0)
    · exact (sameSign p (Finset.mem_union_right _ hp)).1.mp (hpos p hp)
  refine ⟨G, fun x y hxy => ?_⟩
  constructor
  · rintro ⟨c, hc, hn, hm⟩
    exact ⟨c, hc, transfer hxy hc hn hm⟩
  · rintro ⟨c, hc, hn, hm⟩
    exact ⟨c, hc, transfer (fun p h => ⟨(hxy p h).1.symm, (hxy p h).2.symm⟩) hc hn hm⟩

/-- Apply any homogeneous sign description in the Plücker embedding to the
same graph and basis as the necessary condition. The family of minor labels
can in particular be the strictly increasing column selections. -/
theorem HomogeneousUnion.finiteSigns_graph [Finite κ] {T : Set (Point κ)}
    (h : HomogeneousUnion T) {k : ℕ} (e : Positions k) (B : Mat (k + 4) (k + 4) ℝ)
    (s : κ → Fin k → Fin (k + 4)) :
    let v := fun (x : Point (Index k)) j => ((graphFrameIn e x * B).submatrix id (s j)).det
    FiniteSigns {x | ∃ c : ℝ, c ≠ 0 ∧ c • v x ≠ 0 ∧ c • v x ∈ T} := by
  intro v
  apply h.finiteSigns_chart v
  let R := MvPolynomial (Index k) ℝ
  let A : Mat k (k + 4) R :=
    (Matrix.fromCols (1 : Mat k k R) (Matrix.of fun i j => X (i,j))).submatrix id e
  let D : Mat (k + 4) (k + 4) R := B.map C
  intro j
  refine ⟨((A * D).submatrix id (s j)).det, fun x => ?_⟩
  have hA : A.map (eval x) = graphFrameIn e x := by
    ext i j
    simp only [A, Matrix.map_apply, Matrix.submatrix_apply, graphFrameIn, id_eq]
    cases e j with
    | inl a => simp [Matrix.one_apply]
    | inr b => simp
  have hD : D.map (eval x) = B := by
    ext i j
    simp [D]
  rw [RingHom.map_det_submatrix, Matrix.map_mul, hA, hD]
  rfl

end Boundary.Affine

#check @Boundary.Affine.HomogeneousUnion.finiteSigns_chart
#print axioms Boundary.Affine.HomogeneousUnion.finiteSigns_chart
#check @Boundary.Affine.HomogeneousUnion.finiteSigns_graph
#print axioms Boundary.Affine.HomogeneousUnion.finiteSigns_graph
