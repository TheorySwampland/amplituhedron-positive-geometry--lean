import Boundary.Selection
import Boundary.Continuation
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Real loci and finite sign descriptions

Use the finite system of complex equations afforded by Noetherianity.
Separate real and imaginary parts on real inputs. Tau Ceti supplies the
normal form in signs of finitely many real polynomials.
-/

noncomputable section

namespace Boundary.Affine
open Set MvPolynomial Topology Filter TauCeti

variable {ι : Type}

theorem finiteSigns_of_semialgebraic {S : Set (Point ι)} (hs : IsSemialgebraic S) :
    FiniteSigns S := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  refine ⟨Finset.univ.image p, fun x y h => ?_⟩
  change Φ (fun i => SignType.sign (eval x (p i))) ↔ Φ (fun i => SignType.sign (eval y (p i)))
  refine iff_of_eq (congrArg Φ (funext fun i => ?_))
  have ht := h (p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp only [sign_apply, ht.1, ht.2]

theorem semialgebraic_zero {f : Point ι → ℝ} (h : RatOn univ f) :
    IsSemialgebraic {x | f x = 0} := by
  obtain ⟨p,q,hpq⟩ := h
  have he : {x | f x = 0} = {x | eval x p = 0} := by
    ext x
    obtain ⟨hn,hh⟩ := hpq x (mem_univ x)
    simp only [mem_ofPred_eq, hh, div_eq_zero_iff, hn, or_false]
  rw [he]
  exact isSemialgebraic_eval_eq_zero p

theorem semialgebraic_complex_zero (p : Poly ι) :
    IsSemialgebraic {x : Point ι | eval (cx x) p = 0} := by
  obtain ⟨hr,hi⟩ := ratOn_complex_eval (S := univ) (f := id) (fun i => RatOn.coord i) p
  have h := (semialgebraic_zero hr).inter (semialgebraic_zero hi)
  convert h using 1
  ext x
  exact Complex.ext_iff

variable [Finite ι]

theorem semialgebraic_realLocus (P : Variety ι) : IsSemialgebraic (realLocus P) := by
  obtain ⟨F,hF⟩ := P.asIdeal.fg_of_isNoetherianRing
  have he : realLocus P = ⋂ p ∈ (F : Set (Poly ι)), {x : Point ι | eval (cx x) p = 0} := by
    unfold realLocus
    rw [← hF, zeroLocus_span]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_iInter]
    rfl
  rw [he]
  exact IsSemialgebraic.biInter (Finset.finite_toSet F) (fun p _ => semialgebraic_complex_zero p)

omit [Finite ι] in
theorem ri_as_difference (A S : Set (Point ι)) : ri A S = A \ closure (A \ S) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx, fun hc => ?_⟩
    obtain ⟨z, ⟨hz,hn⟩, hh⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
      (eventually_nhdsWithin_iff.mp h)).exists
    exact hn (hh hz)
  · rintro ⟨hx,h⟩
    refine ⟨hx, eventually_nhdsWithin_iff.mpr ?_⟩
    have hv : ∀ᶠ y in 𝓝 x, y ∉ closure (A \ S) :=
      isClosed_closure.isOpen_compl.eventually_mem h
    exact hv.mono fun y hy hA => Classical.byContradiction fun hs => hy (subset_closure ⟨hA,hs⟩)

end Boundary.Affine
