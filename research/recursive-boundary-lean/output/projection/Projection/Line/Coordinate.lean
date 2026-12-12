import Projection.SignedExample
import Projection.AnalyticPull

/-!
# Two ordinary affine coordinates on the projective line

Use the actual Tau Ceti chart homeomorphisms. The real interval and
the two complex residue computations will use the same endpoints.
-/

noncomputable section

namespace Boundary.Canonical.Line

open Set Topology Projective Projectivization

abbrev P (K : Type) [Field K] := Projectivization K (Fin 2 → K)
abbrev V (K : Type) := Parameter K 1

def other (i : Fin 2) : Fin 2 := i.succAbove 0

@[simp] theorem other_zero : other 0 = 1 := by decide
@[simp] theorem other_one : other 1 = 0 := by decide
@[simp] theorem other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> decide
@[simp] theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide
theorem either (i j : Fin 2) : j = i ∨ j = other i := by fin_cases i <;> fin_cases j <;> decide

variable {K : Type}

def vec (z : K) : V K := fun _ => z

@[simp] theorem vec_apply (z : K) (j : Fin 1) : vec z j = z := rfl
@[simp] theorem vec_zero [Zero K] : vec (0 : K) = 0 := rfl
@[simp] theorem vec_zero_apply (u : V K) : vec (u 0) = u :=
  funext fun j => congrArg u (Subsingleton.elim _ j)
theorem vec_eq_zero [Zero K] {u : V K} : u = 0 ↔ u 0 = 0 :=
  ⟨fun h => congrFun h _,fun h => (vec_zero_apply u).symm.trans (congrArg vec h)⟩

theorem continuous_vec [TopologicalSpace K] : Continuous (vec (K := K)) :=
  continuous_pi fun _ => continuous_id

variable [Field K]

def param (i : Fin 2) : V K → P K := (affineChart i).symm

def axis (K : Type) [Field K] (i : Fin 2) : P K := param i 0

def coord (i : Fin 2) (x : P K) : K := affine i x (other i)

theorem coord_eq (i : Fin 2) (x : P K) : coord i x = affineChart i x 0 := by
  induction x using Projectivization.ind with | h v hv =>
  rw [coord,affine_mk,affineChart_mk]
  rfl

theorem param_mem (i : Fin 2) (u : V K) : param i u ∈ affineOpen i :=
  (affineChart i).map_target (mem_univ _)

theorem coord_param (i : Fin 2) (u : V K) : coord i (param i u) = u 0 := by
  rw [coord_eq,param,(affineChart i).right_inv (show u ∈ (affineChart i).target from mem_univ _)]

theorem param_coord {i : Fin 2} {x : P K} (hx : x ∈ affineOpen i) :
    param i (vec (coord i x)) = x := by
  rw [coord_eq,vec_zero_apply]
  exact (affineChart i).left_inv hx

theorem affine_param (i : Fin 2) (u : V K) :
    affine i (param i u) = Fin.insertNth (α := fun _ => K) i 1 u := by
  rw [param,affineChart_symm_apply,affine_mk]
  ext j
  simp

theorem coord_other (i : Fin 2) (x : P K) : coord (other i) x = (coord i x)⁻¹ := by
  simp only [coord,affine,other_other,inv_div]

theorem coord_ne {i : Fin 2} {x : P K} (hx : x ∈ affineOpen i) :
    coord i x ≠ 0 ↔ x ∈ affineOpen (other i) :=
  ⟨fun h => fun he => h (by rw [coord,affine,he,zero_div]),fun h => div_ne_zero h hx⟩

@[simp] theorem axis_coord (i : Fin 2) : coord i (axis K i) = 0 := coord_param i 0
@[simp] theorem axis_mem (i : Fin 2) : axis K i ∈ affineOpen i := param_mem i _
@[simp] theorem axis_notMem (i : Fin 2) : axis K i ∉ affineOpen (other i) :=
  fun h => (coord_ne (axis_mem i)).mpr h (axis_coord i)

theorem cover (i : Fin 2) (x : P K) : x ∈ affineOpen i ∨ x ∈ affineOpen (other i) := by
  obtain ⟨j,hj⟩ := exists_mem_affineOpen x
  rcases either i j with rfl|rfl
  · exact Or.inl hj
  · exact Or.inr hj

theorem away {i : Fin 2} {x : P K} : x ∈ affineOpen (other i) ↔ x ≠ axis K i := by
  refine ⟨fun h e => axis_notMem i (e ▸ h),fun h => ?_⟩
  rcases cover i x with hx|hx
  · apply (coord_ne hx).mp
    intro he
    exact h (by rw [← param_coord hx,he];rfl)
  · exact hx

theorem axis_ne (i : Fin 2) : axis K (other i) ≠ axis K i := away.mp (axis_mem _)

theorem axis_inclusion (i : Fin 2) : Projective.inclusion (axis ℝ i) = axis ℂ i := by
  rw [axis,axis,param,param,affineChart_symm_zero,affineChart_symm_zero,Projective.inclusion,map_mk]
  refine (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,?_⟩
  rw [one_smul]
  ext j
  change _ = Complex.ofReal ((Pi.single i 1 : Fin 2 → ℝ) j)
  by_cases h : j = i <;> simp [h]

theorem param_open [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    (i : Fin 2) : IsOpenEmbedding (param (K := K) i) :=
  isOpenEmbedding_affineChart_symm i

end Boundary.Canonical.Line
