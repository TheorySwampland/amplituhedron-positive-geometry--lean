import Projection.Orient.Projection
import Projection.Grass.Ring

/-!
# A change of target basis on the full set of projected planes

Use Cauchy–Binet in arbitrary rank to write each transformed minor as
a homogeneous linear polynomial in the original coordinates. Its ratios
give the inverse of the changed graph chart.
-/

noncomputable section

namespace Boundary.Projective.Orient

open Set Matrix MvPolynomial Projectivization
open OAI.Problem336.CauchyBinet

attribute [local irreducible] Matrix.det Matrix.inv
set_option maxRecDepth 4096

variable {k n : ℕ}

abbrev Basis (k : ℕ) := Mat (k+4) (k+4) ℝ
abbrev Vec (k : ℕ) := Labels k → ℝ

def term (B : Basis k) (I : Labels k) (s : Finset (Fin (k+4))) : MvPolynomial (Labels k) ℝ :=
  if hs : s.card = k then
    C (B.submatrix (s.orderEmbOfFin hs) I).det * X (s.orderEmbOfFin hs : Labels k)
  else 0

def action (B : Basis k) (I : Labels k) : MvPolynomial (Labels k) ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin (k+4))).powersetCard k, term B I s

theorem action_linear (B : Basis k) (I : Labels k) : (action B I).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ 1 ?_
  intro s hs
  rw [term,dite_eq_left (Finset.mem_powersetCard.mp hs).2]
  exact isHomogeneous_C_mul_X _ _

theorem eval_action (B : Basis k) (Y : Mat k (k+4) ℝ) (I : Labels k) :
    eval (minors Y) (action B I) = minors (Y * B) I := by
  change eval _ _ = (Y * B.submatrix id I).det
  rw [action,map_sum,det_mul_eq_sum_principal_minors,Fintype.card_fin]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hk := (Finset.mem_powersetCard.mp hs).2
  rw [term,dite_eq_left hk,map_mul,eval_C,eval_X,square_product_term _ _ hk]
  rfl

def act (B : Basis k) (x : Vec k) : Vec k := fun I => eval x (action B I)

theorem act_smul (B : Basis k) (r : ℝ) (x : Vec k) : act B (r • x) = r • act B x := by
  funext I
  rw [act,(action_linear B I).eval_smul,pow_one]
  rfl

theorem act_minors (B : Basis k) (Y : Mat k (k+4) ℝ) :
    act B (minors Y) = minors (Y * B) := funext (eval_action B Y)

variable {B : Basis k}

def toVector (B : Basis k) (e : Positions k) (y : Index k → ℝ) : Vec k :=
  minors (Chart.frame e y * B⁻¹)

theorem toVector_act (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) :
    act B (toVector B e y) = minors (Chart.frame e y) := by
  rw [toVector,act_minors,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB)]

theorem toVector_poly (B : Basis k) (e : Positions k) (i : Labels k) :
    ∃ f : MvPolynomial (Index k) ℝ, ∀ x, toVector B e x i = eval x f := by
  refine ⟨aeval (Chart.polynomial e ℝ) (action B⁻¹ i),fun x => ?_⟩
  have he : (fun j => aeval x (Chart.polynomial e ℝ j)) = minors (Chart.frame e x) :=
    funext (Chart.eval_polynomial e x)
  exact (eval_action B⁻¹ (Chart.frame e x) i).symm.trans
    ((comp_aeval_apply (Chart.polynomial e ℝ) (aeval x) (action B⁻¹ i)).trans
      (congrArg (fun z => aeval z (action B⁻¹ i)) he)).symm

theorem toVector_ne (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) :
    toVector B e y ≠ 0 := by
  intro h
  apply Chart.frame_nonzero e y
  rw [← toVector_act hB]
  have ht := act_smul B 0 (toVector B e y)
  rw [zero_smul,zero_smul] at ht
  rw [h,ht]

def planeAt (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) : RLine (Labels k) :=
  mk ℝ _ (toVector_ne hB e y)

def ratios (B : Basis k) (e : Positions k) (v : Vec k) : Index k → ℝ :=
  fun i => act B v (Chart.entry e i) / act B v (Chart.pivot e)

theorem ratios_smul (B : Basis k) (e : Positions k) {r : ℝ} (hr : r ≠ 0) (v : Vec k) :
    ratios B e (r • v) = ratios B e v := by
  funext i
  rw [ratios,act_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_div_mul_left _ _ hr

theorem act_one (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) :
    act B (toVector B e y) (Chart.pivot e) = 1 := by
  rw [toVector_act hB]
  exact Chart.frame_one e _

theorem ratios_inverse (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) :
    ratios B e (toVector B e y) = y := by
  funext i
  rw [ratios,act_one hB,div_one,toVector_act hB]
  exact Chart.frame_entry e y i

def domain (B : Basis k) (e : Positions k) : Set (RLine (Labels k)) :=
  {p | act B p.rep (Chart.pivot e) ≠ 0}

def inverse (B : Basis k) (e : Positions k) (p : RLine (Labels k)) := ratios B e p.rep

theorem domain_mk (B : Basis k) (e : Positions k) (v : Vec k) (hv : v ≠ 0) :
    mk ℝ v hv ∈ domain B e ↔ act B v (Chart.pivot e) ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  change (a : ℝ) • v = (mk ℝ v hv).rep at ha
  simp only [domain,mem_ofPred_eq,← ha,act_smul,Pi.smul_apply,smul_eq_mul,
    mul_ne_zero_iff,and_iff_right a.ne_zero]

theorem inverse_mk (B : Basis k) (e : Positions k) (v : Vec k) (hv : v ≠ 0) :
    inverse B e (mk ℝ v hv) = ratios B e v := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  change (a : ℝ) • v = (mk ℝ v hv).rep at ha
  rw [inverse,← ha,ratios_smul _ _ a.ne_zero]

theorem left_inv (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) :
    inverse B e (planeAt hB e y) = y := by
  rw [planeAt,inverse_mk,ratios_inverse hB]

theorem planeAt_domain (hB : B.det ≠ 0) (e : Positions k) (y : Index k → ℝ) :
    planeAt hB e y ∈ domain B e := by
  rw [planeAt,domain_mk,act_one hB]
  exact one_ne_zero

theorem tree_domain {Z : Mat n (k+4) ℝ} (hn : k+4 ≤ n) (hp : Positive Z) :
    ∃ (B : Basis k) (e : Positions k), B.det ≠ 0 ∧ tree Z ⊆ domain B e := by
  obtain ⟨B,e,hB,he⟩ := common_pivot hn hp
  refine ⟨B,e,hB,?_⟩
  rintro _ ⟨A,ha,hd,h,rfl⟩
  rw [domain_mk,act_minors]
  exact (he A ((sourceFrame_iff_finrank A).mpr ⟨ha,hd⟩)).ne'

end Boundary.Projective.Orient
