import Projection.Form.Differential
import Projection.Orient.Immersion

/-!
# Holomorphic graph coordinates on the complex Grassmannian

The same ordered variables identify the actual affine coordinate algebra
over the complex numbers with the one used for the fraction field.
-/

noncomputable section

namespace Boundary.Canonical.FieldForm

open Projective Projectivization MvPolynomial Set Topology Filter

attribute [local irreducible] Matrix.det Matrix.inv

variable {k : ℕ} (e : Positions k)

def order (k : ℕ) : Fin (4*k) ≃ Index k :=
  Fintype.equivOfCardEq (by simp [Index,Nat.mul_comm])

def arrange (k : ℕ) : Space (4*k) ≃ₜ (Index k → ℂ) where
  toFun u := u ∘ (order k).symm
  invFun x := x ∘ order k
  left_inv u := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

def coordinates : ChartRing (grass k) (Chart.pivot e) ≃ₐ[ℂ] R (4*k) := by
  unfold ChartRing
  rw [Chart.restrict_ideal]
  exact (Ideal.quotientKerAlgEquivOfSurjective
    (f := aeval (R := ℂ) (Chart.polynomial e ℂ)) (Chart.restrict_onto e)).trans
    (renameEquiv ℂ (order k).symm)

def ordered (i : Fin (4*k)) := Chart.entry e (order k i)

def minor (I : Labels k) : R (4*k) :=
  rename (order k).symm (Chart.polynomial e ℂ I)

def graph (u : Space (4*k)) : CLine (Labels k) := Chart.param e (arrange k u)

def graphPoint (u : Space (4*k)) : grass k := Chart.chart e (grass_eq_range k) (arrange k u)

theorem graph_member (u : Space (4*k)) : graph e u ∈ grass k := (graphPoint e u).property

theorem graph_range : Set.range (graph e) = grass k ∩ affineOpen (Chart.pivot e) := by
  rw [grass_eq_range,← Chart.range_param]
  exact (arrange k).surjective.range_comp _

theorem graph_cover {x : CLine (Labels k)} (hx : x ∈ grass k) :
    ∃ e : Positions k, x ∈ Set.range (graph e) := by
  rw [grass_eq_range] at hx
  obtain ⟨e,he⟩ := Chart.cover hx
  exact ⟨e,by rw [graph_range,grass_eq_range,← Chart.range_param]; exact he⟩

theorem eval_minor (u : Space (4*k)) (I : Labels k) :
    eval u (minor e I) = affine (Chart.pivot e) (graph e u) I := by
  rw [minor,eval_rename,Chart.eval_polynomial,graph,Chart.param_affine]
  rfl

theorem read_graph (u : Space (4*k)) :
    affine (Chart.pivot e) (graph e u) ∘ ordered e = u := by
  funext i
  rw [Function.comp_apply,graph,ordered,Chart.recover]
  exact congrArg u ((order k).symm_apply_apply i)

theorem minor_one : minor e (Chart.pivot e) = 1 := by
  apply MvPolynomial.funext
  intro u
  rw [eval_minor,map_one]
  exact affine_self (Chart.param_mem _ _)

theorem minor_ordered (i : Fin (4*k)) : minor e (ordered e i) = X i := by
  apply MvPolynomial.funext
  intro u
  rw [eval_minor,eval_X]
  exact congrFun (read_graph e u) i

theorem analytic_embedding : IsOpenEmbedding (Chart.chart e (grass_eq_range k)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (Chart.chart_injective _ _) ?_
  · have hc : Continuous (fun x : Index k → ℂ => minors (Chart.frame e x)) := by
      apply continuous_pi
      intro i
      exact (show (fun x => minors (Chart.frame e x) i) =
        (fun x => eval x (Chart.polynomial e ℂ i)) from
          funext fun x => (Chart.eval_polynomial _ _ _).symm) ▸ continuous_eval _
    exact (continuous_mk hc (Chart.frame_nonzero e)).subtype_mk _
  · have ha : ContinuousOn (Chart.coords (K := ℂ) e) (affineOpen (Chart.pivot e)) := by
      apply (isQuotientMap_mk'.continuousOn_isOpen_iff (isOpen_affineOpen _)).mpr
      intro v hv
      apply ContinuousAt.continuousWithinAt
      have he : Chart.coords e ∘ mk' ℂ = fun w : {v : Labels k → ℂ // v ≠ 0} =>
          fun i => w.val (Chart.entry e i) / w.val (Chart.pivot e) := by
        funext w i
        rw [Function.comp_apply,mk'_eq_mk,Chart.coords,affine_mk]
      rw [he]
      have h (j : Labels k) : Continuous fun w : {v : Labels k → ℂ // v ≠ 0} => w.val j :=
        (continuous_apply j).comp continuous_subtypeVal
      have hn : v.val (Chart.pivot e) ≠ 0 := (mk_mem_affineOpen_iff _ _ _).mp hv
      exact continuousAt_pi.mpr fun i => (h _).continuousAt.div₀ (h _).continuousAt hn
    intro U hu
    rw [Chart.image_chart]
    exact (ha.isOpen_inter_preimage (isOpen_affineOpen _) hu).preimage continuous_subtypeVal

theorem graph_embedding : IsOpenEmbedding (graphPoint e) :=
  (analytic_embedding e).comp (arrange k).isOpenEmbedding

theorem analytic_graph (u : Space (4*k)) :
    AnalyticAt ℂ (fun v => affine (Chart.pivot e) (graph e v)) u := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (poly_analytic (minor e i) u).congr (Eventually.of_forall fun v => eval_minor e v i)

def graphChart : HolChart (4*k) (grass k) where
  chart := ((graph_embedding e).toOpenPartialHomeomorph _).symm
  pivot := Chart.pivot e
  in_chart u _ := Chart.param_mem _ _
  analytic u _ := analytic_graph e u
  immersion u _ := by
    apply Orient.injective_derivative (g := fun x : Labels k → ℂ => x ∘ ordered e)
      (analytic_graph e u).differentiableAt
    · exact differentiableAt_pi.mpr fun i =>
        (ContinuousLinearMap.proj (ordered e i) : (Labels k → ℂ) →L[ℂ] ℂ).differentiableAt
    · exact Eventually.of_forall (read_graph e)

theorem graph_target : (graphChart e).chart.target = univ := rfl
theorem graph_point : (graphChart e).point = graph e := rfl

theorem smooth_iff {x : CLine (Labels k)} :
    Smooth (4*k) (grass k) x ↔ x ∈ grass k := by
  refine ⟨Smooth.mem,fun hx => ?_⟩
  obtain ⟨e,u,rfl⟩ := graph_cover hx
  exact ⟨graphChart e,u,mem_univ _,rfl⟩

end Boundary.Canonical.FieldForm
