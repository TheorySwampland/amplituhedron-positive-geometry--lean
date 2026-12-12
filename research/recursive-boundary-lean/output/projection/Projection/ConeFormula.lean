import Projection.Image
import Boundary.AllLabels
import Boundary.SignCone

/-!
# A homogeneous sign presentation on the usual increasing Plücker labels

Project the existential formula for all nonnegative full source frames and
one common nonzero real scalar. The resulting cone has a finite sign table.
Covered by positive sections, it has a homogeneous presentation and a precise
comparison with the original real image.
-/

noncomputable section

namespace Boundary.Pivot.Projection

open Set TauCeti MvPolynomial Boundary.Affine Plucker

attribute [local irreducible] Matrix.det Positive
set_option maxRecDepth 4096

abbrev Extra := Option Entries
abbrev Vars := Ordered ⊕ Extra
abbrev RingP := MvPolynomial Vars ℝ

def affineSource : Mat 4 10 RingP := Matrix.of fun i j => X (.inr (some (i,j)))
def weight : RingP := X (.inr none)
def orderedSource (s : Labels) : RingP := (affineSource.submatrix id s.val).det
def scaledMinor (Z : Data) (I : Ordered) : RingP :=
  weight * delta (affineSource * Z.map C) I.val

def incidence (Z : Data) : Set (Point Vars) :=
  ((⋂ s : Labels, {x | 0 ≤ eval x (orderedSource s)}) ∩
    (⋃ s : Labels, {x | 0 < eval x (orderedSource s)})) ∩
    ({x | eval x weight ≠ 0} ∩ ⋂ I : Ordered, {x | eval x (X (.inl I)) = eval x (scaledMinor Z I)})

theorem incidence_semialgebraic (Z : Data) : IsSemialgebraic (incidence Z) :=
  ((IsSemialgebraic.iInter fun s => isSemialgebraic_eval_nonneg (orderedSource s)).inter
    (IsSemialgebraic.iUnion fun s => isSemialgebraic_eval_pos (orderedSource s))).inter
    ((isSemialgebraic_eval_ne_zero _).inter
      (IsSemialgebraic.iInter fun _ => isSemialgebraic_eval_eq _ _))

def chosen (u : Point Extra) : Source := Matrix.of fun i j => u (some (i,j))

theorem eval_affineSource (x : Point Ordered) (u : Point Extra) :
    affineSource.map (eval (Sum.elim x u)) = chosen u := by
  ext i j
  simp [affineSource,chosen]

theorem eval_orderedSource (x : Point Ordered) (u : Point Extra) (s : Labels) :
    eval (Sum.elim x u) (orderedSource s) = ((chosen u).submatrix id s.val).det := by
  rw [orderedSource,RingHom.map_det_submatrix,eval_affineSource]

theorem eval_scaledMinor (Z : Data) (x : Point Ordered) (u : Point Extra) (I : Ordered) :
    eval (Sum.elim x u) (scaledMinor Z I) = (u none • orderedMinors (chosen u * Z)) I := by
  have hz : (Z.map C).map (eval (Sum.elim x u)) = Z := by
    ext i j
    simp
  rw [scaledMinor,map_mul,weight,eval_X,delta,RingHom.map_det_submatrix,
    Matrix.map_mul,eval_affineSource,hz]
  rfl

theorem incidence_iff (Z : Data) (x : Point Ordered) (u : Point Extra) :
    Sum.elim x u ∈ incidence Z ↔ SourceFrame (chosen u) ∧ u none ≠ 0 ∧
      x = u none • orderedMinors (chosen u * Z) := by
  simp only [incidence,mem_inter_iff,mem_iInter,mem_iUnion,mem_ofPred_eq,eval_orderedSource,
    eval_scaledMinor,weight,eval_X,Sum.elim_inl,Sum.elim_inr]
  apply and_congr
  · constructor
    · rintro ⟨h,⟨s,hs⟩⟩
      exact ⟨fun i hi => h ⟨i,hi⟩,s.val,s.property,hs⟩
    · rintro ⟨h,i,hi,hp⟩
      exact ⟨fun s => h s s.property,⟨⟨i,hi⟩,hp⟩⟩
  · exact and_congr_right fun _ => funext_iff.symm

def imageCone (Z : Data) : Set (Point Ordered) :=
  {x | ∃ A : Source, SourceFrame A ∧ ∃ c : ℝ, c ≠ 0 ∧ x = c • orderedMinors (A * Z)}

theorem cone_semialgebraic (Z : Data) : IsSemialgebraic (imageCone Z) := by
  have he : imageCone Z = {x | ∃ u : Point Extra, Sum.elim x u ∈ incidence Z} := by
    ext x
    constructor
    · rintro ⟨A,hA,c,hc,hx⟩
      let u : Point Extra := fun e => e.elim c (fun ij => A ij.1 ij.2)
      exact ⟨u,(incidence_iff Z x u).mpr ⟨hA,hc,hx⟩⟩
    · rintro ⟨u,hu⟩
      obtain ⟨ha,hc,hx⟩ := (incidence_iff Z x u).mp hu
      exact ⟨chosen u,ha,_,hc,hx⟩
  rw [he]
  exact (incidence_semialgebraic Z).setOf_exists_sumElim

theorem cone_scaling (Z : Data) (t : ℝ) (ht : t ≠ 0) (x : Point Ordered) :
    t • x ∈ imageCone Z ↔ x ∈ imageCone Z := by
  constructor
  · rintro ⟨A,hA,c,hc,he⟩
    refine ⟨A,hA,t⁻¹ * c,mul_ne_zero (inv_ne_zero ht) hc,?_⟩
    rw [mul_smul,← he,inv_smul_smul₀ ht]
  · rintro ⟨A,hA,c,hc,he⟩
    exact ⟨A,hA,t*c,mul_ne_zero ht hc,by rw [he,mul_smul]⟩

end Boundary.Pivot.Projection
