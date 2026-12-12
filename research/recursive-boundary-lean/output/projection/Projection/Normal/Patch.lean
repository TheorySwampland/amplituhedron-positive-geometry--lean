import Projection.Normal.Point

/-!
# An eight-dimensional open patch of nonnormal real points

The patch is relatively open in the entire real locus of the fourth
component. Every point belongs to the assigned real interior and has
a non-integrally-closed complex local ring in a standard affine chart.
-/

noncomputable section

namespace Boundary.Normal

open Set Topology Filter Projective Pivot Pivot.Plucker FourStep

attribute [local irreducible] Matrix.det Matrix.inv Positive normalized
set_option maxRecDepth 4096

variable {α β : Type} [TopologicalSpace α] [TopologicalSpace β] {m : ℕ}

/-- The property P holds at every point of the indicated patch. -/
def Throughout (S : Set α) (m : ℕ) (P : α → Prop) : Prop :=
  ∃ U : Set α, IsOpen U ∧ (∀ x ∈ S ∩ U, P x) ∧
    ∃ V : Set (Fin m → ℝ), IsOpen V ∧ V.Nonempty ∧ Nonempty ((S ∩ U : Set α) ≃ₜ V)

theorem Throughout.exists {S : Set α} {P : α → Prop} (h : Throughout S m P) :
    ∃ x ∈ S, P x := by
  obtain ⟨U,_,hp,_,_,⟨y,hy⟩,⟨e⟩⟩ := h
  let x := e.symm ⟨y,hy⟩
  exact ⟨x,x.property.1,hp _ x.property⟩

theorem Throughout.patch {S T : Set α} {P : α → Prop} (h : Throughout S m P)
    (ht : T ⊆ S) (hp : ∀ x, P x → x ∈ T) : Patch T m := by
  obtain ⟨U,hu,hq,V,hV,hn,he⟩ := h
  have heq : T ∩ U = S ∩ U :=
    Subset.antisymm (inter_subset_inter ht Subset.rfl) (fun x hx => ⟨hp _ (hq x hx),hx.2⟩)
  exact ⟨U,hu,V,hV,hn,heq.symm ▸ he⟩

theorem Throughout.embed {S : Set α} {f : α → β} (hf : IsEmbedding f) {P : β → Prop}
    (h : Throughout S m (fun x => P (f x))) : Throughout (f '' S) m P := by
  obtain ⟨U,hU,hp,V,hV,hn,⟨e⟩⟩ := h
  obtain ⟨W,hW,rfl⟩ := hf.isInducing.isOpen_iff.mp hU
  let g := (hf.homeomorphImage (S ∩ f ⁻¹' W)).trans
    (Homeomorph.setCongr (image_inter_preimage f S W))
  refine ⟨W,hW,?_,V,hV,hn,⟨g.symm.trans e⟩⟩
  rintro _ ⟨⟨x,hx,rfl⟩,hw⟩
  exact hp x ⟨hx,hw⟩

theorem Throughout.of_chart {S : Set β} {f : α → β} (hf : IsOpenEmbedding f) {P : β → Prop}
    (h : Throughout (f ⁻¹' S) m (fun x => P (f x))) : Throughout S m P := by
  obtain ⟨U,hU,hp,V,hV,hn,⟨e⟩⟩ := h
  let g := (hf.toIsEmbedding.homeomorphImage (f ⁻¹' S ∩ U)).trans
    (Homeomorph.setCongr (image_preimage_inter f U S))
  refine ⟨f '' U,hf.isOpenMap _ hU,?_,V,hV,hn,⟨g.symm.trans e⟩⟩
  rintro _ ⟨hs,⟨x,hx,rfl⟩⟩
  exact hp x ⟨hs,hx⟩

variable {Z : Data} {Y : Cone} {R : Set Plane}

def BadPatch {ι : Type} (V : Set (CLine ι)) (S : Set (RLine ι)) : Prop :=
  Throughout (real V) 8 (fun x => x ∈ inside V S ∧ BadPoint V x)

theorem BadPatch.eight {ι : Type} {V : Set (CLine ι)} {S : Set (RLine ι)}
    (h : BadPatch V S) : Patch (inside V S) 8 :=
  Throughout.patch h (inside_real _ _) (fun _ hx => hx.1)

theorem BadPatch.not_normal {ι : Type} {V : Set (CLine ι)} {S : Set (RLine ι)}
    (h : BadPatch V S) : ¬ Canonical.Normal V := by
  obtain ⟨_,_,_,hb⟩ := Throughout.exists h
  exact hb.not_normal

theorem fourth_patch (hz : Positive Z)
    (h : ABL.ChartTrace (headBlock Z) (headBlock_pos (n := 8) hz).ne' 12 Y R
      ((physicalWindow hz).face walls) (S₄ (physicalWindow hz) (region (normalized Z))))
    (ho : ∀ᶠ g in 𝓝 Reach.graph₀, OpenData Z g)
    (hc : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), ClosedData Z g) :
    BadPatch (model Y.val) (Projective.embed '' R) := by
  let Q := (physicalWindow hz).face walls
  have hQ : Q.asIdeal = Affine.equations (Reach.fourthChart (normalized Z)) :=
    ((physicalWindow hz).face_equations walls).trans (congrArg Affine.equations (fourth_patch_eq hz))
  have hh : ∀ᶠ g in 𝓝 (Reach.graphOf Reach.D₁), centralGraph g ∈ Affine.realLocus Q :=
    hc.mono fun _ h => closed_graph_mem hz h
  have hall (y : Coord) (hy : central y) : y ∈ Affine.realLocus Q := by
    rw [← centralGraph_bottom hy]
    exact centralGraph_mem_of_eventually hh _
  have hb := boundary_of_trace (normalized_positive (n := 8) hz)
    (headBlock_normalized (n := 8) hz) hz rfl ho
  have ht := eventually_central_of_rowEquations ho.self_of_nhds.valid_referencePoint
    (rank_equations_near hz ho.self_of_nhds)
  have he := eventually_central_equalities hall ht hb
  obtain ⟨U,hU,hu,hp⟩ := eventually_nhds_iff.mp (he.and (OpenData.near_referencePoint ho))
  have hcentral : ∀ y ∈ U, y ∈ Affine.realLocus Q ↔ central y :=
    fun y hy => (hU y hy).1.1
  unfold BadPatch
  rw [real_model,inside_model]
  apply Throughout.embed embed_closed.toIsEmbedding
  apply Throughout.of_chart (graphPoint_isOpenEmbedding (headBlock Z) (headBlock_pos (n := 8) hz).ne')
  rw [h.points]
  refine ⟨U,hu,?_,liftEight ⁻¹' U,hu.preimage continuous_liftEight,
    ⟨bottomEight referencePoint,?_⟩,⟨eightPatchHomeomorph hcentral⟩⟩
  · rintro y ⟨hy,hyU⟩
    have hi := (hU y hyU).1.2.2.mpr ((hcentral _ hyU).mp hy)
    refine ⟨⟨_,show y ∈ graphPoint _ _ ⁻¹' ABL.inside (ABL.real Y) R by
      rw [h.interior];exact hi,rfl⟩,trace_failure h hQ ?_⟩
    refine certificate_of_generators hQ hy ?_ (hU y hyU).2.2
    rintro _ ⟨a,b,x,_,hf,rfl⟩
    exact fourLeafRows_normalized_sparse hz hf
  · change liftEight (bottomEight referencePoint) ∈ U
    rwa [liftEight_bottomEight central_referencePoint]

end Boundary.Normal
