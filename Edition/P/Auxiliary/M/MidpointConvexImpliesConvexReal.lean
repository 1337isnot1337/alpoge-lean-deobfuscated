/- Reading edition
Proves that a continuous real function satisfying the midpoint inequality 2f(z) ≤ f(z − h)
+ f(z + h) for all h ≥ 0 is convex on the whole real line.
-/

module

public import Mathlib
import P.Auxiliary.M.MidpointConvexityAndAntitoneIntegrals

@[expose] public section

open Set
namespace AuxiliaryTheory

theorem convexOn_univ_of_midpoint_convex {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ z h, 0 ≤ h → 2 * f z ≤ f (z - h) + f (z + h)) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  wlog hpq : p < q generalizing p q a b
  · rcases (not_lt.1 hpq).eq_or_lt with rfl | h
    · simp [← add_mul, hab]
    · simpa [add_comm] using this q trivial p trivial b a hb ha (by linarith) h
  obtain rfl : a = 1 - b := by linarith
  have hq := sub_ne_zero.2 hpq.ne'
  have := nonpos_of_midpoint_convex_eq_zero (g := fun u => f u - f p - (f q - f p) / (q - p) * (u - p))
    hpq.le (by fun_prop) (fun c h hh _ _ => by linarith [hm c h hh]) (by simp)
    (by field_simp; ring) ((1 - b) * p + b * q) ⟨by nlinarith, by nlinarith⟩
  have hs : (f q - f p) / (q - p) * ((1 - b) * p + b * q - p) = b * (f q - f p) := by
    field_simp; ring
  linarith

end AuxiliaryTheory
