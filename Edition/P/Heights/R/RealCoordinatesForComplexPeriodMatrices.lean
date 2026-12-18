/- Reading edition
Shows that every complex vector has the form Ωa + b for real vectors a and b when the
imaginary part of Ω is positive definite.
Warning: `jet_block_map_eq_top` is this real coordinate decomposition. It
involves no jets and no block map.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.RealPeriodCoordinates
open Matrix
theorem jet_block_map_eq_top {n : Type} [Fintype n] [DecidableEq n] (Ω : Matrix n n ℂ) (h : (Ω.map Complex.im).PosDef) (z : n → ℂ) :
    ∃ a b : n → ℝ, Ω *ᵥ (fun i => (a i : ℂ)) + (fun i => (b i : ℂ)) = z := by
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.isUnit fun i => (z i).im
  refine ⟨a, fun i => (z i - (Ω *ᵥ fun i => (a i : ℂ)) i).re, funext fun i => Complex.ext (by simp) ?_⟩
  have := congrFun ha i
  simp only [mulVec, dotProduct, map_apply] at this
  simp [mulVec, dotProduct, this]
end CanonicalHeights2.P.RealPeriodCoordinates
