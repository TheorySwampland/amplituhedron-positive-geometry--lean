import Projection.Inheritance

/-!
# Equivalence with the atlas recursion for a given initial pair

On a pair satisfying the initial algebraic and real requirements, all
unoriented fields other than the atlas pass to every assigned descendant.
In dimension zero irreducibility and the dimension force a single point.
No orientation, normality or meromorphic-form assertion is recovered here.
-/

noncomputable section

namespace Boundary.Projective

open Set Topology TopologicalSpace Canonical Projectivization MvPolynomial

variable {ι : Type} {X Y : Set (CLine ι)} {S : Set (RLine ι)} {n : ℕ} {normal : Bool}
local instance {ι : Type} : TopologicalSpace (CLine ι) := zariski ι

theorem region_data (h : Region n X S) : Geometry false n X S :=
  ⟨h.equations,h.irreducible,h.dimension,h.nonempty,h.subset,h.closed,
    h.semialgebraic,h.dense,by simp⟩

theorem region_iff (h : Geometry normal n X S) : Region n X S ↔ atlas n X S :=
  ⟨Region.charts,fun ha => ⟨h.equations,h.irreducible,h.dimension,h.nonempty,
    h.subset,h.closed,h.semialgebraic,h.dense,ha⟩⟩

theorem t1_zariski : T1Space (CLine ι) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp x.rep_ne_zero
  apply isOpen_compl_iff.mp
  intro p hp
  have he (y : CLine ι) : y = x ↔ ∀ j, eval y.rep (pointEquation x.rep i j) = 0 := by
    have h := pointEquation_iff x.rep_ne_zero hi y.rep_ne_zero
    rwa [mk_rep,mk_rep] at h
  have hn : ¬ ∀ j, eval p.rep (pointEquation x.rep i j) = 0 := fun h => hp ((he p).mpr h)
  obtain ⟨j,hj⟩ := not_forall.mp hn
  exact ⟨_,_,pointEquation_homogeneous _ _ _,hj,fun q hq hx => hq ((he q).mp hx j)⟩

theorem single_point (hi : IsIrreducible X) (hd : topologicalKrullDim X = 0) :
    X.Subsingleton := by
  let _ : T1Space (CLine ι) := t1_zariski
  let _ : IrreducibleSpace X := isIrreducible_iff_irreducibleSpace.mp hi
  intro x hx y hy
  let A : IrreducibleCloseds X := ⟨{⟨y,hy⟩},isIrreducible_singleton,isClosed_singleton⟩
  let B : IrreducibleCloseds X :=
    ⟨univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  have h : B ≤ A := Order.krullDim_nonpos_iff_forall_isMax.mp hd.le A
    (show A ≤ B from subset_univ _)
  have he : (⟨x,hx⟩ : X) ∈ A := h (show (⟨x,hx⟩ : X) ∈ B from mem_univ _)
  exact congrArg Subtype.val (show (⟨x,hx⟩ : X) = ⟨y,hy⟩ from he)

theorem zero_data (h : Geometry normal 0 X S) :
    X.Subsingleton ∧ S = real X := by
  have hu := single_point h.irreducible (by simpa using h.dimension)
  obtain ⟨x,hx⟩ := h.nonempty
  refine ⟨hu,Subset.antisymm h.subset (fun y hy => ?_)⟩
  exact (show x = y from inclusion_injective (hu (h.subset hx) hy)) ▸ hx

theorem divisor.proper (h : divisor X S Y n) (hg : Geometry normal (n+1) X S) : Y ⊂ X := by
  refine ⟨h.subset hg,fun he => ?_⟩
  have hd := hg.dimension
  rw [Subset.antisymm he (h.subset hg),h.2.2] at hd
  exact (Nat.ne_of_lt (Nat.lt_succ_self n)) (by exact_mod_cast hd)

theorem piece_proper (Y : Set (CLine ι)) (hg : Geometry normal n X S) :
    piece X S Y ⊂ S := by
  have hs : piece X S Y ⊆ boundary X S := piece_subset hg.closed hg.subset hg.dense
  refine ⟨hs.trans sdiff_subset,fun ht => ?_⟩
  have he : inside X S = ∅ :=
    eq_empty_of_forall_notMem fun _ hi => (hs (ht (inside_sub _ _ hi))).2 hi
  have hc := inside_of_closed hg.closed hg.dense
  rw [he,closure_empty] at hc
  exact hg.nonempty.ne_empty hc.symm

variable [Fintype ι]

theorem recursive_iff (h : Geometry normal n X S) :
    Recursive n X S ↔ Atlases n X S := by
  refine ⟨Recursive.atlases,?_⟩
  induction n generalizing normal X S with
  | zero => exact fun ha => ⟨(region_iff h).mpr ha,zero_data h⟩
  | succ n ih =>
    exact fun ha => ⟨(region_iff h).mpr ha.1,fun Y hy =>
      ih (hy.inherit h) (ha.2 Y hy)⟩

theorem exact_recursion :
    Recursive n X S ↔ Geometry false n X S ∧ Atlases n X S := by
  refine ⟨fun h => ⟨?_,h.atlases⟩,fun h => (recursive_iff h.1).mpr h.2⟩
  cases n <;> exact region_data h.1

end Boundary.Projective
