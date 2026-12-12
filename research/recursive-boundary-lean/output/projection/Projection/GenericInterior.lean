import Projection.Component

/-!
# The real interior on a component still generates that component

A Zariski-dense real semialgebraic trace on an irreducible complex variety
has a single dense sign clause. Its equations hold everywhere on the variety.
The remaining strict inequalities cut out an open set in the real locus,
since the projection from nonzero vectors is open.
-/

noncomputable section

namespace Boundary.Projective

open Set MvPolynomial Projectivization Topology
open scoped Classical

variable {ι : Type}
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

theorem real_vanish {v : ι → ℝ} (hv : v ≠ 0)
    {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) :
    eval (inclusion (mk ℝ v hv)).rep (MvPolynomial.map Complex.ofRealHom p) = 0 ↔
      eval v p = 0 := by
  rw [inclusion_vanish _ (hp.map _),← MvPolynomial.map_eval]
  exact Complex.ofReal_eq_zero.trans (homogeneous_vanish hv hp)

abbrev Clause (ι : Type) := Finset (MvPolynomial ι ℝ) × Finset (MvPolynomial ι ℝ)

def basic (a : Clause ι) : Set (RLine ι) :=
  {x | ∃ v : ι → ℝ, ∃ hv : v ≠ 0, mk ℝ v hv = x ∧
    (∀ p ∈ a.1, eval v p = 0) ∧ ∀ p ∈ a.2, 0 < eval v p}

theorem signs.clauses {D : Set (RLine ι)} (hs : signs D) :
    ∃ L : Finset (Clause ι), (∀ a ∈ L, ∀ p ∈ a.1, ∃ d, p.IsHomogeneous d) ∧
      ∀ x, x ∈ D ↔ ∃ a ∈ L, x ∈ basic a := by
  obtain ⟨T,⟨L,hh,he⟩,ht⟩ := hs
  refine ⟨L,fun a ha p hp => hh a ha p (Finset.mem_union_left _ hp),?_⟩
  intro x
  rw [ht]
  constructor
  · rintro ⟨v,hv,hn,rfl⟩
    obtain ⟨a,ha,hp,hq⟩ := (he v).mp hv
    exact ⟨a,ha,v,hn,rfl,hp,hq⟩
  · rintro ⟨a,ha,v,hv,rfl,hp,hq⟩
    exact ⟨v,(he v).mpr ⟨a,ha,hp,hq⟩,hv,rfl⟩

variable {Y : Set (CLine ι)} {D : Set (RLine ι)} {a : Clause ι}

theorem dense_clause (hi : IsIrreducible Y) (hs : signs D)
    (hd : closure (inclusion '' (real Y ∩ D)) = Y) :
    ∃ a : Clause ι, (∀ p ∈ a.1, ∃ d, p.IsHomogeneous d) ∧ basic a ⊆ D ∧
      Y ⊆ closure (inclusion '' (real Y ∩ basic a)) := by
  obtain ⟨L,hh,he⟩ := hs.clauses
  let F (a : Clause ι) := closure (inclusion '' (real Y ∩ basic a))
  have hc : ∀ C ∈ L.image F, IsClosed C := by
    intro C hC
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
    exact isClosed_closure
  have hle : Y ⊆ ⋃₀ (L.image F : Set (Set (CLine ι))) := by
    apply hd.ge.trans
    apply closure_minimal _ ((L.image F).finite_toSet.isClosed_sUnion hc)
    rintro _ ⟨x,⟨hy,hx⟩,rfl⟩
    obtain ⟨a,ha,hm⟩ := (he x).mp hx
    exact ⟨F a,Finset.mem_image_of_mem _ ha,subset_closure ⟨x,⟨hy,hm⟩,rfl⟩⟩
  obtain ⟨C,hC,h⟩ := isIrreducible_iff_sUnion_isClosed.mp hi _ hc hle
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hC
  exact ⟨b,hh b hb,fun x hx => (he x).mpr ⟨b,hb,hx⟩,h⟩

theorem clause_inside (hh : ∀ p ∈ a.1, ∃ d, p.IsHomogeneous d)
    (ha : basic a ⊆ D) (hd : Y ⊆ closure (inclusion '' (real Y ∩ basic a))) :
    real Y ∩ basic a ⊆ inside Y (real Y ∩ D) := by
  have he {w : ι → ℝ} (hw : w ≠ 0) (hy : mk ℝ w hw ∈ real Y)
      (p : MvPolynomial ι ℝ) (hp : p ∈ a.1) : eval w p = 0 := by
    obtain ⟨d,h⟩ := hh p hp
    apply (real_vanish hw h).mp
    apply (closure_iff_vanish _ _).mp (hd hy) d _ (h.map _)
    rintro _ ⟨_,⟨_,v,hv,rfl,hp',_⟩,rfl⟩
    exact (real_vanish hv h).mpr (hp' p hp)
  let W : Set {v : ι → ℝ // v ≠ 0} := ⋂ p ∈ a.2, {w | 0 < eval w.val p}
  have ho : IsOpen W := isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const ((MvPolynomial.continuous_eval p).comp continuous_subtypeVal)
  let U := mk' ℝ '' W
  rintro _ ⟨hy,v,hv,rfl,_,ht⟩
  refine ⟨⟨_,hy⟩,mem_interior.mpr ⟨Subtype.val ⁻¹' U,?_,
    (isOpenMap_mk' _ ho).preimage continuous_subtypeVal,?_⟩,rfl⟩
  · intro x hx
    obtain ⟨w,hw,h⟩ := hx
    refine ⟨x.property,ha ⟨w.val,w.property,h,he w.property (show mk' ℝ w ∈ real Y by rw [h];exact x.property),?_⟩⟩
    exact fun p hp => Set.mem_iInter₂.mp hw p hp
  · exact ⟨⟨v,hv⟩,Set.mem_iInter₂.mpr ht,rfl⟩

theorem signs.interior_dense (hs : signs D) (hi : IsIrreducible Y)
    (hd : closure (inclusion '' (real Y ∩ D)) = Y) :
    closure (inclusion '' inside Y (real Y ∩ D)) = Y := by
  obtain ⟨a,hh,ha,h⟩ := dense_clause hi hs hd
  refine Subset.antisymm ((closure_mono (image_mono ?_)).trans hd.le)
    (h.trans (closure_mono (image_mono (clause_inside hh ha h))))
  rintro _ ⟨x,hx,rfl⟩
  exact (interior_subset (s := (Subtype.val : real Y → RLine ι) ⁻¹' (real Y ∩ D)) hx)

theorem divisor.real_interior [Finite ι] {X : Set (CLine ι)} {S : Set (RLine ι)}
    {n : ℕ} (h : divisor X S Y n) (hs : signs (boundary X S)) :
    closure (inclusion '' inside Y (real Y ∩ boundary X S)) = Y :=
  hs.interior_dense h.irreducible h.trace

end Boundary.Projective
