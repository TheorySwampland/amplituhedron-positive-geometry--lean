import Projection.Form.Graph

/-!
# Relative Zariski opens and analytic charts

A nonempty open subset in the ordinary topology of a complex graph
chart determines all polynomial identities. Consequently a dense
Zariski open is met arbitrarily near every point of every analytic
chart, with no common-pivot assumption.
-/

noncomputable section

namespace Boundary.Canonical.FieldForm

open Projective Projectivization MvPolynomial Set Topology Filter

variable {ι : Type} {d k : ℕ}

theorem zariski_analytic {U : Set (CLine ι)} (h : @IsOpen _ (zariski ι) U) :
    IsOpen U := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨m,F,hf,hxF,hF⟩ := h x hx
  refine ⟨nonzeroSet F,hF,?_,hxF⟩
  rw [← isQuotientMap_mk'.isOpen_preimage]
  have he : mk' ℂ ⁻¹' nonzeroSet F = Subtype.val ⁻¹' {v | eval v F ≠ 0} := by
    ext v
    rw [mem_preimage,mk'_eq_mk,nonzeroSet,mem_ofPred_eq,mem_preimage,mem_ofPred_eq]
    exact not_congr (homogeneous_vanish v.property hf)
  rw [he]
  exact (isOpen_ne_fun (continuous_eval F) continuous_const).preimage continuous_subtypeVal

theorem pivot_open (i : ι) : @IsOpen _ (zariski ι) (affineOpen i) := by
  intro x hx
  exact ⟨1,X i,isHomogeneous_X _ _,
    show eval x.rep (X i) ≠ 0 by rw [eval_X];exact hx,
    fun y hy => by change eval y.rep (X i) ≠ 0 at hy;rw [eval_X] at hy;exact hy⟩

theorem domain_open (a : TopForm ι d) : @IsOpen _ (zariski ι) a.domain := by
  have he (y : CLine ι) : affine a.pivot y = (y.rep a.pivot)⁻¹ • y.rep :=
    funext fun _ => div_eq_inv_mul _ _
  simp only [TopForm.domain,he]
  exact Boundary.Normal.polynomial_open _ _

theorem dense_of_open (hk : 1 ≤ k) {U : Set (CLine (Labels k))}
    (ho : @IsOpen _ (zariski _) U) (hn : (grass k ∩ U).Nonempty) :
    DenseOpen (grass k) (grass k ∩ U) := by
  let _ : TopologicalSpace (CLine (Labels k)) := zariski _
  exact ⟨⟨U,ho,rfl⟩,Subset.antisymm (closure_minimal inter_subset_left
    (closed_of_real_equations (grass_defined hk)))
      (subset_closure_inter_of_isPreirreducible_of_isOpen (grass_irreducible k).2 ho hn)⟩

theorem pivot_dense (hk : 1 ≤ k) (e : Positions k) :
    DenseOpen (grass k) (grass k ∩ affineOpen (Chart.pivot e)) :=
  dense_of_open hk (pivot_open _) (by rw [← graph_range]; exact range_nonempty _)

theorem graph_generates (e : Positions k) {U : Set (Index k → ℂ)}
    (hu : IsOpen U) (hn : U.Nonempty) :
    grass k ⊆ @closure _ (zariski _) (Chart.param e '' U) := by
  let _ : TopologicalSpace (CLine (Labels k)) := zariski _
  have hsub : Set.range (Chart.param (K := ℂ) e) ⊆ closure (Chart.param e '' U) := by
    rintro _ ⟨x,rfl⟩
    rw [closure_iff_vanish]
    intro m F hf hv
    have he : (fun z => eval z (Chart.restrict e F)) = (fun _ => (0 : ℂ)) := by
      obtain ⟨w,hw⟩ := hn
      apply (AnalyticOnNhd.eval_mvPolynomial (Chart.restrict e F)).eq_of_eventuallyEq
        analyticOnNhd_const (z₀ := w)
      filter_upwards [hu.mem_nhds hw] with y hy
      rw [Chart.eval_restrict]
      exact (homogeneous_vanish _ hf).mp (hv _ ⟨y,hy,rfl⟩)
    apply (homogeneous_vanish _ hf).mpr
    rw [← Chart.eval_restrict]
    exact congrFun he x
  rw [Chart.range_param,← grass_eq_range] at hsub
  have hn' : (grass k ∩ affineOpen (Chart.pivot e)).Nonempty := by
    rw [← graph_range]; exact range_nonempty _
  exact (subset_closure_inter_of_isPreirreducible_of_isOpen (grass_irreducible k).2
    (pivot_open _) hn').trans (closure_minimal hsub isClosed_closure)

variable {D : Set (CLine (Labels k))}

theorem meets_open (hd : DenseOpen (grass k) D) {W : Set (grass k)}
    (hw : IsOpen W) (hn : W.Nonempty) : ∃ x ∈ W, x.val ∈ D := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨e,y,hy⟩ := Chart.chart_cover (grass_eq_range k) p
  let U := Chart.chart e (grass_eq_range k) ⁻¹' W
  have hu : IsOpen U := hw.preimage (analytic_embedding e).continuous
  have hm : y ∈ U := by unfold U; rwa [mem_preimage,hy]
  have hs := graph_generates e hu ⟨y,hm⟩
  obtain ⟨q,hq⟩ := hd.nonempty (grass_irreducible k).1
  have hq' := hs (hd.subset hq)
  obtain ⟨⟨O,ho,rfl⟩,_⟩ := hd
  let _ : TopologicalSpace (CLine (Labels k)) := zariski _
  obtain ⟨_,hz,z,hz',rfl⟩ := mem_closure_iff.mp hq' O ho hq.2
  exact ⟨Chart.chart e (grass_eq_range k) z,hz',Subtype.property _,hz⟩

theorem frequent (hd : DenseOpen (grass k) D) (c : HolChart d (grass k))
    {u : Space d} (hu : u ∈ c.chart.target) : ∃ᶠ v in 𝓝 u, c.point v ∈ D := by
  intro hf
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp (show {v | c.point v ∉ D} ∈ 𝓝 u from hf)
  have he := c.chart.symm.isOpen_image_of_subset_source (ho.inter c.chart.open_target)
    inter_subset_right
  obtain ⟨_,⟨v,hv',rfl⟩,h⟩ := meets_open hd he ⟨_,u,⟨hm,hu⟩,rfl⟩
  exact hv hv'.1 h

theorem rational_iff (hk : 1 ≤ k) (a : TopForm (Labels k) (4*k)) :
    a.RationalOn (grass k) ↔ (grass k ∩ a.domain).Nonempty := by
  refine ⟨fun h => h.1.nonempty (grass_irreducible k).1,fun hn => ?_⟩
  have hd := dense_of_open hk (domain_open a) hn
  exact ⟨hd,fun c _ hu => (frequent hd c hu).mono fun _ h => h.2⟩

theorem graph_continuous (e : Positions k) : Continuous (graph e) :=
  continuous_subtypeVal.comp (graph_embedding e).continuous

theorem graph_open (e : Positions k) (hd : DenseOpen (grass k) D) :
    IsOpen (graph e ⁻¹' D) := by
  obtain ⟨⟨O,ho,rfl⟩,_⟩ := hd
  rw [preimage_inter,preimage_eq_univ_iff.mpr (range_subset_iff.mpr (graph_member e)),univ_inter]
  exact (zariski_analytic ho).preimage (graph_continuous e)

theorem graph_nonempty (e : Positions k) (hd : DenseOpen (grass k) D) :
    (graph e ⁻¹' D).Nonempty :=
  (frequent hd (graphChart e) (u := 0) (mem_univ _)).exists

end Boundary.Canonical.FieldForm
