import Projection.Orient.Action
import Projection.Grass.Initial
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# One coordinate system for the entire real interior

A change of target basis gives an open Grassmannian chart. If its
domain contains the region, the inverse chart embeds the full relative
interior as an open set in Euclidean space, including every component.
-/

noncomputable section

namespace Boundary.Projective.Orient

open Set Matrix Projectivization Canonical Topology

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {k : ℕ} {B : Basis k} (hk : 1 ≤ k) (hB : B.det ≠ 0) (e : Positions k)

theorem continuous_vector (B : Basis k) (e : Positions k) :
    Continuous (toVector B e) := by
  apply continuous_pi
  intro i
  obtain ⟨p,hp⟩ := toVector_poly B e i
  rw [show (fun x => toVector B e x i) = (fun x => MvPolynomial.eval x p) from funext hp]
  exact MvPolynomial.continuous_eval p

theorem continuous_plane : Continuous (planeAt hB e) :=
  continuous_mk (continuous_vector B e) (toVector_ne hB e)

theorem plane_mem (hk : 1 ≤ k) (y : Index k → ℝ) : planeAt hB e y ∈ real (grass k) := by
  rw [real_grass_eq hk,mem_range_encode]
  exact ⟨_,toVector_ne hB e y,rfl⟩

theorem covered {x : RLine (Labels k)} (hk : 1 ≤ k) (hB : B.det ≠ 0)
    (hx : x ∈ real (grass k)) (hd : x ∈ domain B e) : x ∈ Set.range (planeAt hB e) := by
  rw [real_grass_eq hk,mem_range_encode] at hx
  obtain ⟨A,ha,rfl⟩ := hx
  rw [domain_mk,act_minors] at hd
  obtain ⟨y,hy⟩ := Chart.factor e (A * B) hd
  let P := (A * B).submatrix id (Chart.pivot e)
  have he : A = P * (Chart.frame e y * B⁻¹) := by
    rw [← Matrix.mul_assoc]
    exact (Matrix.mul_nonsing_inv_cancel_right B A (isUnit_iff_ne_zero.mpr hB)).symm.trans
      (congrArg (fun M : Mat k (k+4) ℝ => M * B⁻¹) hy)
  refine ⟨y,Eq.symm ((mk_eq_mk_iff' ℝ _ _ ha (toVector_ne hB e y)).mpr ⟨P.det,?_⟩)⟩
  funext I
  exact (Matrix.det_mul P ((Chart.frame e y * B⁻¹).submatrix id I)).symm.trans
    (congrArg (fun T => minors T I) he.symm)

theorem open_coordinates (B : Basis k) (e : Positions k) {U : Set (Index k → ℝ)}
    (hu : IsOpen U) : IsOpen (domain B e ∩ inverse B e ⁻¹' U) := by
  let D := {x : Vec k | act B x (Chart.pivot e) ≠ 0}
  have hc (j) : Continuous (fun x => act B x j) := MvPolynomial.continuous_eval _
  have ho : IsOpen D := isOpen_ne_fun (hc _) continuous_const
  have hr : ContinuousOn (ratios B e) D := by
    intro x hx
    exact (continuousAt_pi.mpr fun i => (hc _).continuousAt.div₀
      (hc (Chart.pivot e)).continuousAt hx).continuousWithinAt
  rw [← isQuotientMap_mk'.isOpen_preimage]
  have he : mk' ℝ ⁻¹' (domain B e ∩ inverse B e ⁻¹' U) =
      Subtype.val ⁻¹' (D ∩ ratios B e ⁻¹' U) := by
    ext x
    simp only [mem_preimage,mem_inter_iff,mk'_eq_mk,domain_mk,inverse_mk]
    rfl
  rw [he]
  exact (hr.isOpen_inter_preimage ho hu).preimage continuous_subtypeVal

def chart (hk : 1 ≤ k) (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) :
    real (grass k) := ⟨planeAt hB e y,plane_mem hB e hk y⟩

theorem open_chart (hk : 1 ≤ k) (hB : B.det ≠ 0) (e : Positions k) :
    IsOpenEmbedding (chart hk hB e) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_plane hB e).subtype_mk _) ?_ ?_
  · exact fun x y h => (show Function.LeftInverse (inverse B e) (planeAt hB e) from
      left_inv hB e).injective (congrArg Subtype.val h)
  · intro U hu
    have he : chart hk hB e '' U = Subtype.val ⁻¹' (domain B e ∩ inverse B e ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨planeAt_domain hB e y,show inverse B e (planeAt hB e y) ∈ U by rwa [left_inv]⟩
      · rintro ⟨hd,hu⟩
        obtain ⟨y,hy⟩ := covered e hk hB x.property hd
        exact ⟨y,by rw [← left_inv hB e y,hy];exact hu,Subtype.ext hy⟩
    rw [he]
    exact (open_coordinates _ _ hu).preimage continuous_subtypeVal

variable {S : Set (RLine (Labels k))}

def includeInside (S : Set (RLine (Labels k))) (x : inside (grass k) S) :
    real (grass k) := ⟨x.val,inside_real _ _ x.property⟩

theorem include_open (S : Set (RLine (Labels k))) : IsOpenEmbedding (includeInside S) := by
  change IsOpenEmbedding (Set.inclusion (inside_real (grass k) S))
  refine ⟨IsEmbedding.inclusion _,?_⟩
  rw [Set.range_inclusion]
  change IsOpen ((Subtype.val : real (grass k) → _) ⁻¹' inside (grass k) S)
  rw [inside,preimage_image_eq _ Subtype.val_injective]
  exact isOpen_interior

def position (B : Basis k) (e : Positions k) (x : inside (grass k) S) := inverse B e x.val

theorem position_inverse (hk : 1 ≤ k) (hB : B.det ≠ 0)
    (hs : S ⊆ domain B e) (x : inside (grass k) S) :
    planeAt hB e (position B e x) = x.val := by
  obtain ⟨y,hy⟩ := covered e hk hB (inside_real _ _ x.property) (hs (inside_sub _ _ x.property))
  rw [position,← hy,left_inv]

theorem position_open (hk : 1 ≤ k) (hB : B.det ≠ 0) (hs : S ⊆ domain B e) :
    IsOpenEmbedding (position (S := S) B e) := by
  apply IsOpenEmbedding.of_comp _ (open_chart hk hB e)
  rw [show chart hk hB e ∘ position B e = includeInside S from
    funext fun x => Subtype.ext (position_inverse e hk hB hs x)]
  exact include_open S

def reorder (k : ℕ) (K : Type) [NontriviallyNormedField K] :
    (Index k → K) ≃L[K] Parameter K (4*k) :=
  ContinuousLinearEquiv.piCongrLeft K (fun _ => K)
    (Fintype.equivOfCardEq (by simp [Index,Nat.mul_comm]))

end Boundary.Projective.Orient
