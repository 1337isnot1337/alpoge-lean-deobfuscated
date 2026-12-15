/- Reading edition
Computes canonical orders on the rational function field at infinity, equal to −2, and at
finite points, equal to 0, proving its genus is zero.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace RationalGenus

variable {k : Type} [Field k] [IsCurveFunctionField k (RatFunc k)]

private theorem ratFunc_X_ne_const_of_pole (hC : orderConstZero) {P : Place5 k (RatFunc k)}
    (hP : P.order3 RatFunc.X = -1) (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  rw [h] at hP
  by_cases hc : c = 0
  · rw [hc, map_zero, Place5.valuation_order_zero] at hP
    exact absurd hP (by norm_num)
  · rw [hC k (RatFunc k) P c hc] at hP
    exact absurd hP (by norm_num)

private theorem canonical_order_at_infinity (hK : canonicalOrderUniformizer) (hM : OrderMul) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : Place5 k (RatFunc k)} (hP : P.order3 RatFunc.X = -1) :
    Φ.K P = -2 := by
  have hXNeZero : (RatFunc.X : RatFunc k) ≠ 0 := by
    intro h
    rw [h, Place5.valuation_order_zero] at hP
    exact absurd hP (by norm_num)
  have hz : P.order3 (RatFunc.X : RatFunc k)⁻¹ = 1 := by
    rw [P.valuation_order_inv hM hXNeZero, hP]; rfl
  rw [hK k (RatFunc k) Φ P _ hz, Derivation.leibniz_inv, ← hx, Φ.hD, smul_eq_mul, mul_one, hx,
    P.order_neg10 hM, P.order_pow18 hM (inv_ne_zero hXNeZero), hz]
  norm_num

private theorem canonical_order_at_finite_point (hK : canonicalOrderUniformizer) (hM : OrderMul) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : Place5 k (RatFunc k)} {a : k}
    (hP : P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) : Φ.K P = 0 := by
  rw [hK k (RatFunc k) Φ P _ hP, map_sub, Derivation.map_algebraMap, sub_zero, ← hx, Φ.hD,
    P.order_one13 hM]
  rfl

end RationalGenus

theorem rational_genus_step : RationalGenusStep := by
  intro hDensity hPl hScoreBound hK hM _hA hC hEstimates hFactor22 hFApplied k _ _ _
  have : IsCurveFunctionField k (RatFunc k) := hDensity k
  refine ⟨this, ?_⟩
  obtain ⟨hPlaces, -, ⟨Pinf, hPinf, huniq⟩⟩ := hPl k
  obtain ⟨D, hD⟩ := hFApplied k (RatFunc k) RatFunc.X (RationalGenus.ratFunc_X_ne_const_of_pole hC hPinf)
  let Φ : Frame k (RatFunc k) := ⟨RatFunc.X, D, hD⟩
  have hCanonical : Φ.K = Finsupp.single Pinf (-2) := by
    ext P
    by_cases hP : P = Pinf
    · subst hP
      rw [Finsupp.single_eq_same]
      exact RationalGenus.canonical_order_at_infinity hK hM Φ rfl hPinf
    · rw [Finsupp.single_eq_of_ne hP]
      rcases hPlaces P with ⟨a, ha⟩ | h
      · exact RationalGenus.canonical_order_at_finite_point hK hM Φ rfl ha
      · exact absurd (huniq P h) hP
  have h := hScoreBound k (RatFunc k) Φ
  rw [hCanonical, Divisor2.indexWeight, Finsupp.sum_single_index rfl] at h
  omega

end ArithmeticCore.ValuedFunctionFields
