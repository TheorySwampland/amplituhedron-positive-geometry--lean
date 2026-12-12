import Projection.FrameSigns

/-!
# Projective signs for an arbitrary semialgebraic family of real planes

The family includes every full frame of each plane. Scaling its first row
realizes every nonzero scalar on the ordered minors, including both signs.
-/

noncomputable section

namespace Boundary.ABL

open Set TauCeti Boundary.Affine Pivot Pivot.Plucker

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

def coordinates (S : Set Plane) := frameMinors '' representatives S

theorem coordinates_iff (S : Set Plane) {A : Frame} {p : Plane}
    (ha : rowSpace A = p.space) : p ∈ S ↔ orderedMinors A ∈ coordinates S := by
  constructor
  · exact fun hp => ⟨unpack A,mem_representatives.mpr ⟨p,hp,ha⟩,rfl⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨q,hq,hb⟩ := mem_representatives.mp hx
    have hA : Module.finrank ℝ (rowSpace A) = 4 := by rw [ha,p.dimension]
    have hB : Module.finrank ℝ (rowSpace (unpack.symm x)) = 4 := by rw [hb,q.dimension]
    have hm := (rowSpace_eq_ordered hB hA).mpr ⟨1,one_ne_zero,by rw [one_smul];exact he⟩
    exact (show q = p from Plane.ext (hb.symm.trans (hm.trans ha))) ▸ hq

theorem coordinates_smul (S : Set Plane) {t : ℝ} (ht : t ≠ 0)
    {y : Point Ordered} (hy : y ∈ coordinates S) : t • y ∈ coordinates S := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨p,hp,he⟩ := mem_representatives.mp hx
  let U : Chart := Matrix.diagonal ![t,1,1,1]
  have hd : U.det = t := by simp [U,Matrix.det_diagonal,Fin.prod_univ_four]
  have hr := (rowSpace_mul_left U _ (hd.symm ▸ ht)).trans he
  have hm : orderedMinors (U * unpack.symm x) = U.det • frameMinors x :=
    funext fun i => Matrix.det_mul U ((unpack.symm x).submatrix id i.val)
  rw [← hd,← hm]
  exact (coordinates_iff S hr).mp hp

theorem coordinates_scaling (S : Set Plane) (t : ℝ) (ht : t ≠ 0) (y : Point Ordered) :
    t • y ∈ coordinates S ↔ y ∈ coordinates S := by
  refine ⟨fun h => ?_,coordinates_smul S ht⟩
  simpa only [inv_smul_smul₀ ht] using coordinates_smul S (inv_ne_zero ht) h

theorem signs_of_representatives {S : Set Plane} (hs : IsSemialgebraic (representatives S)) :
    OrderedSigns S := by
  have hf := finiteSigns_of_semialgebraic (frameMinors_image hs)
  refine ⟨sections (coordinates S),sections_signs hf,?_⟩
  intro A p ha
  rw [coordinates_iff S ha]
  exact sections_iff (coordinates_scaling S) (ordered_nonzero A p ha)

end Boundary.ABL
