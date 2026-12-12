import Boundary.Extension

/-!
# A real six-dimensional completion would give a common transversal

Uncompiled auxiliary draft. The main real-locus argument uses the polynomial
rank equations and does not rely on this optional six-dimensional statement.
-/

noncomputable section

namespace Boundary.Transversal

open Matrix
open Boundary.Reach (Columns Leaf Vec minor D₀)

def e₀ : Leaf := ![1, 0, 0, 0, 0, 0]
def e₁ : Leaf := ![0, 1, 0, 0, 0, 0]
def e₂ : Leaf := ![0, 0, 1, 0, 0, 0]
def e₃ : Leaf := ![0, 0, 0, 1, 0, 0]

def rowAt (D : Columns) (i : Fin 2) : Leaf := fun j => D j i

/-- Nontrivial intersection with a specified two-generator subspace. -/
def Hits (B : Submodule ℝ Leaf) (u v : Leaf) : Prop :=
  ∃ w ∈ B, w ≠ (0 : Leaf) ∧ w ∈ Submodule.span ℝ ({u,v} : Set Leaf)

structure Completion (D : Columns) (u v : Leaf) (B : Submodule ℝ Leaf) : Prop where
  dim : Module.finrank ℝ B = 4
  rows : ∀ i, rowAt D i ∈ B
  leaf₁ : Hits B e₀ e₁
  leaf₂ : Hits B e₂ e₃
  leaf₃ : Hits B e₄ e₅
  leaf₄ : Hits B u v

private def out (E : Columns) : Leaf →ₗ[ℝ] V where
  toFun := project E
  map_add' := project_add E
  map_smul' := project_smul E

private theorem dim_ge_pair {n : ℕ} (N : Mat 2 n ℝ) {P : Submodule ℝ (Fin n → ℝ)}
    (h : ∀ i, N.row i ∈ P) {i j : Fin n}
    (hdet : (N.submatrix id ![i,j]).det ≠ 0) : 2 ≤ Module.finrank ℝ P := by
  have hle : Submodule.span ℝ (Set.range N.row) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact h k
  have hlow := N.rank_submatrix_le id ![i,j]
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hlow
  have hmono := Submodule.finrank_mono hle
  rw [Matrix.finrank_span_range_row] at hmono
  exact hlow.trans hmono

private theorem dim_projection_le {D : Columns} {u v : Leaf} {B : Submodule ℝ Leaf}
    (h : Completion D u v B) (he : Normalized D) :
    Module.finrank ℝ (LinearMap.range ((out D).domRestrict B)) ≤ 2 := by
  let g := (out D).domRestrict B
  have hker : ∀ i, rowAt D i ∈ (LinearMap.ker g).map B.subtype := by
    intro i
    refine ⟨⟨_, h.rows i⟩, ?_, rfl⟩
    change project D (rowAt D i) = 0
    apply (project_eq_zero_iff he _).mpr
    fin_cases i
    · exact ⟨1, 0, fun j => by simp [rowAt]⟩
    · exact ⟨0, 1, fun j => by simp [rowAt]⟩
  have hpair := dim_ge_pair (Matrix.of (rowAt D)) hker (i := 4) (j := 5) (by
    rw [Matrix.det_fin_two]
    change D 4 0 * D 5 1 - D 5 0 * D 4 1 ≠ 0
    simp [he.1, he.2])
  have hlower := hpair.trans (Submodule.finrank_map_le B.subtype (LinearMap.ker g))
  have hnull := g.finrank_range_add_finrank_ker
  have hbound : Module.finrank ℝ (LinearMap.range g) + 2 ≤ 4 :=
    (Nat.add_le_add (Nat.le_refl _) hlower).trans (hnull.trans h.dim).le
  change Module.finrank ℝ (LinearMap.range g) ≤ 2
  omega

private theorem Hits.combination {B : Submodule ℝ Leaf} {u v : Leaf}
    (h : Hits B u v) (D : Columns) : ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧
      r • project D u + s • project D v ∈ LinearMap.range ((out D).domRestrict B) := by
  obtain ⟨w, hw, hn, hm⟩ := h
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hm
  refine ⟨r, s, ?_, ⟨⟨_, hw⟩, ?_⟩⟩
  · by_cases hr : r = 0
    · exact Or.inr fun hs => hn (by simp [hr, hs])
    · exact Or.inl hr
  · change project D (r • u + s • v) = _
    rw [project_add, project_smul, project_smul]

private theorem Hits.graph {D : Columns} {B : Submodule ℝ Leaf} {u v : Leaf}
    (h : Hits B u v) (hd : (left (project D u) (project D v)).det ≠ 0) :
    Meets (LinearMap.range ((out D).domRestrict B))
      (residualMap (graph (project D u) (project D v))) := by
  obtain ⟨r,s,hn,hp⟩ := h.combination D
  refine ⟨_, hp, ?_, ?_⟩
  · intro he
    have h₀ : r * project D u 0 + s * project D v 0 = 0 := congrFun he 0
    have h₁ : r * project D u 1 + s * project D v 1 = 0 := congrFun he 1
    rw [Matrix.det_fin_two] at hd
    change project D u 0 * project D v 1 - project D v 0 * project D u 1 ≠ 0 at hd
    rcases hn with hr|hs
    · apply hr
      apply (mul_eq_zero.mp ?_).resolve_right hd
      linear_combination project D v 1 * h₀ - project D v 0 * h₁
    · apply hs
      apply (mul_eq_zero.mp ?_).resolve_right hd
      linear_combination project D u 0 * h₁ - project D u 1 * h₀
  · rw [map_add, map_smul, map_smul]
    change r • residual _ _ + s • residual _ _ = 0
    rw [(graph_contains hd).1, (graph_contains hd).2, smul_zero, smul_zero, add_zero]

private theorem proj_axis₁ (D : Columns) (r s : ℝ) :
    r • project D e₀ + s • project D e₁ = ![r, s, 0, 0] := by
  funext i
  fin_cases i <;> simp [project, e₀, e₁]

private theorem proj_axis₂ (D : Columns) (r s : ℝ) :
    r • project D e₂ + s • project D e₃ = ![0, 0, r, s] := by
  funext i
  fin_cases i <;> simp [project, e₂, e₃]

private theorem axis_dim {P : Submodule ℝ V} {a b c d : ℝ}
    (h : ![a,b,0,0] ∈ P) (h' : ![0,0,c,d] ∈ P)
    (hn : a ≠ 0 ∨ b ≠ 0) (hn' : c ≠ 0 ∨ d ≠ 0) : 2 ≤ Module.finrank ℝ P := by
  let M : Mat 2 4 ℝ := !![a,b,0,0;0,0,c,d]
  have hr : ∀ i, M.row i ∈ P := by
    intro i
    fin_cases i
    · exact h
    · exact h'
  rcases hn with ha|hb <;> rcases hn' with hc|hd
  · exact dim_ge_pair M hr (i := 0) (j := 2) (by
      rw [Matrix.det_fin_two]; simpa [M] using mul_ne_zero ha hc)
  · exact dim_ge_pair M hr (i := 0) (j := 3) (by
      rw [Matrix.det_fin_two]; simpa [M] using mul_ne_zero ha hd)
  · exact dim_ge_pair M hr (i := 1) (j := 2) (by
      rw [Matrix.det_fin_two]; simpa [M] using mul_ne_zero hb hc)
  · exact dim_ge_pair M hr (i := 1) (j := 3) (by
      rw [Matrix.det_fin_two]; simpa [M] using mul_ne_zero hb hd)

/-- A genuine completion in the six-dimensional space descends to a common
transversal in the four-dimensional quotient. -/
theorem no_completion {D : Columns} {u v : Leaf}
    (he : Normalized D) (hv : Valid D u v) (B : Submodule ℝ Leaf) :
    ¬ Completion D u v B := by
  intro h
  let P := LinearMap.range ((out D).domRestrict B)
  obtain ⟨a,b,hn,hx⟩ := h.leaf₁.combination D
  obtain ⟨c,d,hn',hy⟩ := h.leaf₂.combination D
  rw [proj_axis₁] at hx
  rw [proj_axis₂] at hy
  apply no_common hv.hdisc P
  refine ⟨(dim_projection_le h he).antisymm (axis_dim hx hy hn hn'), ?_, ?_,
    h.leaf₃.graph hv.h3, h.leaf₄.graph hv.h4⟩
  · refine ⟨_, hx, ?_, ?_⟩
    · intro hz
      exact hn.elim (fun h => h (congrFun hz 0)) (fun h => h (congrFun hz 1))
    · funext j
      fin_cases j <;> rfl
  · refine ⟨_, hy, ?_, ?_⟩
    · intro hz
      exact hn'.elim (fun h => h (congrFun hz 2)) (fun h => h (congrFun hz 3))
    · funext j
      fin_cases j <;> rfl

theorem no_completion_raw {D : Columns} {u v : Leaf}
    (hd : minor (D 4) (D 5) ≠ 0) (hv : Valid (normalize D) u v) (B : Submodule ℝ Leaf) :
    ¬ Completion D u v B := by
  intro h
  apply no_completion (normalized hd) hv B
  refine ⟨h.dim, ?_, h.leaf₁, h.leaf₂, h.leaf₃, h.leaf₄⟩
  intro i
  fin_cases i
  · have he : rowAt (normalize D) 0 =
        (D 5 1 / minor (D 4) (D 5)) • rowAt D 0 -
        (D 5 0 / minor (D 4) (D 5)) • rowAt D 1 := by
      funext j
      simp [normalize, rowAt, minor, div_eq_mul_inv]
      ring
    rw [show rowAt (normalize D) (⟨0, by decide⟩ : Fin 2) = _ from he]
    exact B.sub_mem (B.smul_mem _ (h.rows 0)) (B.smul_mem _ (h.rows 1))
  · have he : rowAt (normalize D) 1 =
        (D 4 0 / minor (D 4) (D 5)) • rowAt D 1 -
        (D 4 1 / minor (D 4) (D 5)) • rowAt D 0 := by
      funext j
      simp [normalize, rowAt, minor, div_eq_mul_inv]
      ring
    rw [show rowAt (normalize D) (⟨1, by decide⟩ : Fin 2) = _ from he]
    exact B.sub_mem (B.smul_mem _ (h.rows 1)) (B.smul_mem _ (h.rows 0))

open Filter Topology

theorem neighborhood_no_completion :
    ∀ᶠ p in 𝓝 (D₀, ninth, tenth), ∀ B, ¬ Completion p.1 p.2.1 p.2.2 B :=
  reference_neighborhood.mono fun _ h => no_completion_raw h.1 h.2

end Boundary.Transversal
