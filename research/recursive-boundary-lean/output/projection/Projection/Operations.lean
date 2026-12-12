import Projection.Vectors
import Projection.Transport
import Projection.Closure

/-!
# Semialgebraicity of the projective A.1 operations

This part uses real scalar extension, the open quotient map from nonzero
vectors, and the real closed field projection theorem. It applies to all
finite coordinate sets and to every boundary component.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology Projectivization MvPolynomial TauCeti

variable {ι : Type} {X Y : Set (CLine ι)} {S T : Set (RLine ι)}

theorem definedOverReal.eq_zero {v : ι → ℝ} (hv : v ≠ 0)
    {E : Finset (MvPolynomial ι ℝ)} (hE : ∀ p ∈ E, ∃ d, p.IsHomogeneous d)
    (he : ∀ x, x ∈ X ↔ ∀ p ∈ E, eval x.rep (MvPolynomial.map Complex.ofRealHom p) = 0) :
    mk ℝ v hv ∈ real X ↔ ∀ p ∈ E, eval v p = 0 := by
  rw [real,mem_preimage,he]
  exact forall_congr' fun p => forall_congr' fun hp => real_vanish hv (hE p hp).choose_spec

theorem definedOverReal.closed_real (h : definedOverReal X) : IsClosed (real X) := by
  obtain ⟨E,hE,he⟩ := h
  apply (isQuotientMap_iff_isClosed.mp isQuotientMap_mk').2 (real X) |>.mpr
  have hm : mk' ℝ ⁻¹' real X =
      ⋂ p ∈ (E : Set _), {w : {v : ι → ℝ // v ≠ 0} | eval w.val p = 0} := by
    ext w
    simp only [mem_preimage,mem_iInter,mem_ofPred_eq,Finset.mem_coe]
    exact eq_zero w.property hE he
  rw [hm]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq ((MvPolynomial.continuous_eval p).comp continuous_subtypeVal) continuous_const

theorem inside_sub (X : Set (CLine ι)) (S : Set (RLine ι)) : inside X S ⊆ S := by
  rw [inside_eq]
  exact fun _ hx => mem_of_mem_nhdsWithin hx.1 hx.2

theorem inside_real (X : Set (CLine ι)) (S : Set (RLine ι)) : inside X S ⊆ real X := by
  rw [inside_eq]
  exact fun _ hx => hx.1

theorem vectors_inside (X : Set (CLine ι)) (S : Set (RLine ι)) :
    vectors (inside X S) = Affine.ri (vectors (real X)) (vectors S) := by
  rw [inside_eq,ABL.relative_complement,vectors_sdiff,vectors_relative_closure,
    vectors_sdiff,ABL.relative_complement]

variable [Finite ι]

theorem definedOverReal.signs_real (h : definedOverReal X) : signs (real X) := by
  obtain ⟨E,hE,he⟩ := h
  rw [signs_iff]
  have hm : vectors (real X) = ({0} : Set (ι → ℝ))ᶜ ∩
      ⋂ p ∈ (E : Set _), {v : ι → ℝ | eval v p = 0} := by
    ext v
    simp only [mem_vectors,mem_inter_iff,mem_compl_iff,mem_singleton_iff,mem_iInter,
      mem_ofPred_eq,Finset.mem_coe]
    exact ⟨fun ⟨hv,h⟩ => ⟨hv,(eq_zero hv hE he).mp h⟩,
      fun ⟨hv,h⟩ => ⟨hv,(eq_zero hv hE he).mpr h⟩⟩
  rw [hm]
  exact (isSemialgebraic_singleton _).compl.inter
    (IsSemialgebraic.biInter E.finite_toSet fun p _ => isSemialgebraic_eval_eq_zero p)

theorem signs.inter (hs : signs S) (ht : signs T) : signs (S ∩ T) := by
  rw [signs_iff,vectors_inter]
  exact (signs_iff.mp hs).inter (signs_iff.mp ht)

theorem signs.sdiff (hs : signs S) (ht : signs T) : signs (S \ T) := by
  rw [signs_iff,vectors_sdiff]
  exact (signs_iff.mp hs).sdiff (signs_iff.mp ht)

theorem signs.inside (hs : signs S) (hx : definedOverReal X) : signs (Projective.inside X S) := by
  rw [signs_iff,vectors_inside]
  exact Affine.semialgebraic_ri (signs_iff.mp hx.signs_real) (signs_iff.mp hs)

theorem signs.regularize (hs : signs S) (hx : definedOverReal X) :
    signs (Projective.regularize X S) := by
  rw [signs_iff,regularize_eq,vectors_relative_closure]
  exact (signs_iff.mp hx.signs_real).inter (signs_iff.mp (hs.inside hx)).closure

theorem signs.boundary (hs : signs S) (hx : definedOverReal X) :
    signs (Projective.boundary X S) :=
  hs.sdiff (hs.inside hx)

theorem signs.piece {n : ℕ} (hs : signs S) (hx : definedOverReal X) (hd : divisor X S Y n) :
    signs (Projective.piece X S Y) :=
  (hd.equations.signs_real.inter (hs.boundary hx)).regularize hd.equations

end Boundary.Projective
