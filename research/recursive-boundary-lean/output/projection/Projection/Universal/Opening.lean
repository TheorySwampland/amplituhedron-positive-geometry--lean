import Projection.Universal.Weight

/-!
# Small positive parameters reach a relatively open set on the third face

The rational inverse section recovers the fourth opening exactly as
t times the positive span of the last pair. All other strict conditions
persist from t = 0.
-/

noncomputable section

namespace Boundary.Universal

open Reach Filter Topology

variable {u v : Leaf} (h : Ordered u v) (t : ℝ)

def input (u v : Leaf) (t : ℝ) : Input := (u+v,family u v t)

theorem continuous_input (u v : Leaf) : Continuous (input u v) :=
  continuous_const.prodMk (continuous_family u v)

include h

theorem res_four : res 4 (input u v t) =
    ![(u+v) 4*t + offset u v 2*(1-slope u v 2),-offset u v 2] := by
  simp only [input,res,last_eq h]
  change leg ((u+v) 4) (v 4) (slope u v 2) (1+t) - (u+v) 4 • ![(1:ℝ),0] = _
  have he : (u+v) 4 * slope u v 2 - v 4 = offset u v 2 := rfl
  rw [leg,he]
  funext i
  fin_cases i <;> simp
  ring

theorem col_five : family u v t 5 =
    ![(u+v) 5*(1+t) + offset u v 2*(1-slope u v 2),-offset u v 2] := by
  change leg ((u+v) 5) (v 5) (slope u v 2) (1+t) = _
  have he : (u+v) 5 * slope u v 2 - v 5 = offset u v 2 := high_offset h 2
  rw [leg,he]

theorem input_last : last (input u v t) = ![1,0] := last_eq h t

theorem gap_eq : gap (input u v t) = offset u v 2 := by
  rw [gap,res_four h,input_last h]
  simp [minor]

theorem ratio_last : ratios (input u v t) 2 = 1 := by
  change minor (family u v t 5) (last (input u v t)) / gap (input u v t) = 1
  rw [input_last h,col_five h,gap_eq h]
  simp [minor,(offset_pos h 2).ne']

theorem opening_eq : opening (input u v t) = span u v 2 * t := by
  rw [opening,res_four h,gap_eq h]
  change minor _ (family u v t 5) / offset u v 2 - (u+v) 5 = ((u+v) 5 - (u+v) 4) * t
  rw [col_five h,sub_eq_iff_eq_add,div_eq_iff (offset_pos h 2).ne']
  simp [minor]
  ring

theorem small_good : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Good (input u v t) := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), Closed.Ready (input u v t) :=
    (continuous_input u v).continuousAt.eventually (Closed.eventually_ready (ready h))
  filter_upwards [hh] with t hs ht
  refine ⟨hs.hpivot,hs.hW,hs.hfirst,?_,?_,hs.htail⟩
  · intro i
    fin_cases i
    · exact hs.hx 0
    · exact hs.hx 1
    · exact (ratio_last h t).symm ▸ one_pos
  · rw [opening_eq h]
    exact mul_pos (span_pos h _) ht

omit h in
theorem open_image {D : Columns} (hd : Good (u+v,D)) :
    ∀ᶠ g in 𝓝 (graphOf D), Reachable (u+v) (frameOf D g) := by
  have hc := (continuous_const (y := u+v)).prodMk (continuous_frameOf D)
  have ht := hc.tendsto (graphOf D)
  rw [frameOf_graphOf (D := D) hd.htail.ne'] at ht
  exact (ht.eventually (eventually_good hd)).mono fun _ hg => reachable_of_good hg

end Boundary.Universal
