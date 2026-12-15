/- Reading edition
Shows that graded elements satisfying linked quadratic and eighth power relations force a
constant whose square times t² equals a coefficient, with (s² + s)⁴ = c²(1 + t)⁸.
-/

import P.Arithmetic.C.CrossPairDerivativeApproximation

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

namespace CharTwoValuedField
variable {κ : Type} [Field κ] {G : CharTwoValuedField κ}

theorem exists_const_of_eighth_power_relations {t s s' y y' u u' : κ} (ht : t ∉ G.C) (hs : G.H t 1 s) (hs' : G.H t 1 s')
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (hGEq : s ^ 2 + s = s' ^ 2 + s' * t)
    (e1 : (s + s' * t) ^ 4 * t = t ^ 7 * y + y')
    (e2 : (s ^ 2 + s) ^ 4 * t = t ^ 7 * u + u') :
    ∃ haAux7 ∈ G.C, u = haAux7 ^ 2 * t ^ 2 ∧ (s ^ 2 + s) ^ 4 = haAux7 ^ 2 * (1 + t) ^ 8 := by
  have two := G.two
  obtain ⟨hy2, hy1, -⟩ := low ht (g := (s + s' * t) ^ 4) (by hh) hy hy' e1
  obtain ⟨hu2, hu1, -⟩ := low ht (g := (s ^ 2 + s) ^ 4) (by hh) hu hu' e2
  have hka : G.H t 0 (s' ^ 4 + t ^ 2 * y) := cancel_mul_bound (hAdjoinTop5 4) (show G.H t 4 (s' ^ 4 + t ^ 2 * y) by hh)
    (show G.H t (4 + 0) (s ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two)
  have e3 : u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 = 0 := zero18 ht (hAdjoinTop5 6)
    (show G.H t 2 (u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2) by hh)
    (show G.H t 4 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + ((s + s' * t) ^ 4 + t ^ 6 * y) ^ 2 +
      (s' ^ 4 + t ^ 2 * y) * t ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two) (by norm_num)
  have hUEq6 : u = (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 := by c2 two, e3
  have hEstimate12 := zero18 ht (hAdjoinTop5 4) (x := y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4)
    (show G.H t 8 (y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4) by hh)
    (show G.H t 2 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + (s' ^ 4 + t ^ 2 * y) ^ 2) by hh)
    (by c2 two, t ^ 6 * hUEq6 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * hGEq) (by norm_num)
  refine ⟨s' ^ 4 + t ^ 2 * y, H.toC hka, hUEq6, ?_⟩
  c2 two, t ^ 4 * hEstimate12 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * hGEq
end CharTwoValuedField

end ArithmeticCore.GaussNorm
