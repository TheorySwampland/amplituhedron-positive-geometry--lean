import Boundary.Rational
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Real charts with rational coordinate functions on both sides -/

noncomputable section

namespace Boundary

open Affine

/-- A Euclidean chart whose coordinate functions in both directions admit
polynomial numerators and denominators without poles on the given domains. -/
structure Bichart (ι : Type) extends OpenPartialHomeomorph (Point ι) (Point ι) where
  forward_rat : ∀ i, RatOn source (fun x => toFun x i)
  inverse_rat : ∀ i, RatOn target (fun y => invFun y i)

end Boundary
