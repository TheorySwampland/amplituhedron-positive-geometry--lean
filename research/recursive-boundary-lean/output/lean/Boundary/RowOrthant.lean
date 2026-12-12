import Boundary.ParameterOpen
import Boundary.PivotTest
import Boundary.Factor

/-!
# Row-space membership in a real orthant

Both signs of the four opening coordinates are tested. The source is
quantified over every full-rank nonnegative frame, so a different lift of
the same target point cannot restore an excluded negative coordinate.
-/

noncomputable section

open Filter Topology

namespace Boundary.Pivot

attribute [local irreducible] Matrix.det Matrix.inv Positive

variable {Z : Data} {u : Chart}

/-- A nonvanishing bracket suffices to convert equality of the row spaces
to the frame test with an invertible change of basis. -/
theorem rowSpace_image_iff {Y : Frame} {I : Fin 4 → Fin 10} (hp : bracket Y Z I ≠ 0) :
    (∃ C : Source, SourceFrame C ∧ rowSpace (C * Z) = rowSpace Y) ↔
      ∃ C : Source, SourceFrame C ∧ ∃ U : Chart, U.det ≠ 0 ∧ Y = U * (C * Z) := by
  constructor
  · rintro ⟨C, hc, he⟩
    obtain ⟨U, hU⟩ := rowSpace_le_iff.mp he.ge
    refine ⟨C, hc, U, ?_, hU.symm⟩
    rw [← hU, bracket_mul_left] at hp
    exact (mul_ne_zero_iff.mp hp).1
  · rintro ⟨C, hc, U, hu, he⟩
    exact ⟨C, hc, by rw [he, rowSpace_mul_left U _ hu]⟩

/-- The ordinary row family and the four adjacent operations give exactly
the same graph coordinates, including for openings of either sign. -/
theorem coord_openSource_get (Z : Data) (hu : u ∈ strict) :
    coord (openSource (getA u) (getB u) (getX u) (getT u) * Z) =
      coord (rowSource u * Z) := by
  rw [openSource_get hu, Matrix.mul_assoc,
    coord_mul_left _ _ (scale_det_pos (getX_pos hu)).ne']

theorem coord_openSource_param (Z : Data) {a b x : Fin 4 → ℝ}
    (hx : ∀ i, 0 < x i) (t : Fin 4 → ℝ) :
    coord (openSource a b x t * Z) = coord (rowSource (param a b x t) * Z) := by
  rw [openSource_eq_scale _ _ _ _ hx, Matrix.mul_assoc, coord_mul_left _ _ (scale_det_pos hx).ne']

/-- The actual image criterion in the original external coordinates, without
normalizing the first eight rows or selecting a target frame chart. -/
theorem rowSource_physical_iff (hZ : Positive Z)
    (hu : u ∈ strict) (ht : ∀ i, 0 ≤ u i (opening i)) :
    ∀ᶠ v in 𝓝 u,
      0 < bracket (rowSource v * Z) Z denominatorLabels ∧
      ((∃ C : Source, SourceFrame C ∧ rowSpace (C * Z) = rowSpace (rowSource v * Z)) ↔
        ∀ i, 0 ≤ v i (opening i)) := by
  have hs : StrictCore (getA u) (getB u) (getX u) := hu
  have ht' : ∀ i, 0 ≤ getT u i := fun i => (getT_nonneg_iff hu i).mpr (ht i)
  have hnear := eventually_bracket_openSource (Z := fun _ : Chart => Z) (p := u)
    (a := getA) (b := getB) (x := getX) (t := getT) hZ hs ht' continuousAt_const
    (continuousAt_getA hu) (continuousAt_getB hu) (continuousAt_getX hu)
    (continuousAt_getT hu)
  filter_upwards [isOpen_strict.eventually_mem hu, hnear] with v hv hw
  have hc : StrictCore (getA v) (getB v) (getX v) := hv
  have hscale := scale_det_pos (getX_pos hv)
  constructor
  · have hd := hw.1
    rw [openSource_get hv, Matrix.mul_assoc, bracket_mul_left] at hd
    exact (mul_pos_iff_of_pos_left hscale).mp hd
  · rw [← rowSpace_mul_left (scale (getX v)) (rowSource v * Z) hscale.ne', ← Matrix.mul_assoc,
      ← openSource_get hv, rowSpace_image_iff hw.1.ne', openSource_image_iff hZ hc hw.1 hw.2]
    exact forall_congr' (getT_nonneg_iff hv)

/-- Local physical membership is exactly the nonnegative orthant in
independent row coordinates. The neighborhood ranges over all 16 coordinates. -/
theorem rowSource_image_iff (hZ : Positive Z)
    (h : Z.submatrix (fun i : Fin 8 => i.castSucc.castSucc) id = 1)
    (hu : u ∈ strict) (ht : ∀ i, 0 ≤ u i (opening i)) :
    ∀ᶠ v in 𝓝 u,
      (∃ C : Source, SourceFrame C ∧
        rowSpace (C * Z) = rowSpace (lift (coord (rowSource v * Z)))) ↔
      ∀ i, 0 ≤ v i (opening i) := by
  filter_upwards [rowSource_physical_iff hZ hu ht] with v hv
  have hp : (piv (rowSource v * Z)).det ≠ 0 := by
    rw [← bracket_denominator _ h]
    exact hv.1.ne'
  have he := (rowSpace_eq_lift_iff (rowSource v * Z) (coord (rowSource v * Z))).mpr ⟨hp, rfl⟩
  rw [← he]
  exact hv.2

end Boundary.Pivot
