import Projection.Operations

/-!
# Finite homogeneous signs for the whole tree image in every size

Use a polynomial map in the source entries and a common scalar. Remove
the zero vector only after projection. Under the positivity hypotheses
the map on source planes is total, by the independent rank theorem.
-/

noncomputable section

namespace Boundary.Projective

open Set MvPolynomial Projectivization TauCeti

attribute [local irreducible] Matrix.det

variable {k n : ℕ}

abbrev Entries (k n : ℕ) := Option (Fin k × Fin n)
abbrev Selection (k n : ℕ) := {s : Fin k → Fin n // StrictMono s}

def genericFrame (k n : ℕ) : Mat k n (MvPolynomial (Entries k n) ℝ) :=
  Matrix.of fun i j => X (some (i,j))

def matrixAt (x : Entries k n → ℝ) : Mat k n ℝ :=
  Matrix.of fun i j => x (some (i,j))

def minorAt (i : Selection k n) := ((genericFrame k n).submatrix id i.val).det

def weighted (Z : Mat n (k + 4) ℝ) (i : Labels k) :=
  X (none : Entries k n) * (((genericFrame k n * Z.map C).submatrix id i).det)

theorem genericFrame_eval (x : Entries k n → ℝ) :
    (genericFrame k n).map (eval x) = matrixAt x := by
  ext i j
  simp [genericFrame,matrixAt]

theorem minorAt_eval (x : Entries k n → ℝ) (i : Selection k n) :
    eval x (minorAt i) = ((matrixAt x).submatrix id i.val).det := by
  rw [minorAt,RingHom.map_det_submatrix,genericFrame_eval]

theorem weighted_eval (Z : Mat n (k + 4) ℝ) (x : Entries k n → ℝ) :
    (fun i => eval x (weighted Z i)) = x none • minors (matrixAt x * Z) := by
  have hz : (Z.map C).map (eval x) = Z := by ext i j; simp
  funext i
  rw [weighted,map_mul,eval_X,RingHom.map_det_submatrix,Matrix.map_mul,genericFrame_eval,hz]
  rfl

theorem sources_semialgebraic (k n : ℕ) :
    IsSemialgebraic {x : Entries k n → ℝ | SourceFrame (matrixAt x)} := by
  have he : {x : Entries k n → ℝ | SourceFrame (matrixAt x)} =
      (⋂ i : Selection k n, {x | 0 ≤ eval x (minorAt i)}) ∩
        (⋃ i : Selection k n, {x | 0 < eval x (minorAt i)}) := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion,minorAt_eval]
    constructor
    · rintro ⟨h,i,hi,hp⟩
      exact ⟨fun s => h s s.property,⟨⟨i,hi⟩,hp⟩⟩
    · rintro ⟨h,⟨s,hs⟩⟩
      exact ⟨fun i hi => h ⟨i,hi⟩,s,s.property,hs⟩
  rw [he]
  exact (IsSemialgebraic.iInter fun _ => isSemialgebraic_eval_nonneg _).inter
    (IsSemialgebraic.iUnion fun _ => isSemialgebraic_eval_pos _)

theorem vectors_tree (Z : Mat n (k + 4) ℝ) :
    vectors (tree Z) = ({0} : Set (Labels k → ℝ))ᶜ ∩
      (fun x i => eval x (weighted Z i)) '' {x | SourceFrame (matrixAt x)} := by
  ext v
  rw [mem_vectors]
  constructor
  · rintro ⟨hv,A,hA,hd,hn,he⟩
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp he.symm
    let x : Entries k n → ℝ := fun t => t.elim c (fun ij => A ij.1 ij.2)
    exact ⟨hv,x,(sourceFrame_iff_finrank A).mpr ⟨hA,hd⟩,(weighted_eval Z x).trans hc⟩
  · rintro ⟨hv,x,hx,rfl⟩
    obtain ⟨hA,hd⟩ := (sourceFrame_iff_finrank _).mp hx
    have hn : minors (matrixAt x * Z) ≠ 0 := by
      intro he
      exact hv ((weighted_eval Z x).trans (by rw [he,smul_zero]))
    exact ⟨hv,matrixAt x,hA,hd,hn,((mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨x none,(weighted_eval Z x).symm⟩).symm⟩

theorem tree_signs (Z : Mat n (k + 4) ℝ) : signs (tree Z) := by
  rw [signs_iff,vectors_tree]
  exact (isSemialgebraic_singleton _).compl.inter
    ((sources_semialgebraic k n).image_eval (weighted Z))

theorem range_signs {Z : Mat n (k + 4) ℝ} (hn : k + 4 ≤ n) (hp : Positive Z) :
    signs (Set.range (mapPlane hn hp)) := tree_range hn hp ▸ tree_signs Z

end Boundary.Projective
