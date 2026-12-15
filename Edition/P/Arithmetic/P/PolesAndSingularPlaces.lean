/- Reading edition
Shows a function with a pole is neither constant nor regular there, and proves that at
each singular point of a weighted plane presentation the coordinates meet a unique place
with vanishing order two.
-/

import P.Arithmetic.S.SingularPointVanishingOrder
import P.Arithmetic.W.WeightedPlanePresentationDegrees

namespace ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus

open ArithmeticCore.ValuedFunctionFields

theorem ne_const_of_pole {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) (P : Place5 k F) {t : F} (ht : P.order3 t < 0) (c : k) : t ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuation_order_zero] at ht
    exact lt_irrefl _ ht
  · rw [hL.valZero k F P c hc] at ht
    exact lt_irrefl _ ht

theorem not_regular_of_pole {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (P : Place5 k F) {t : F} (ht : P.order3 t < 0) : ¬ P.OrderAtLeast3 0 t := by
  rintro (h | h)
  · rw [h, P.valuation_order_zero] at ht
    exact lt_irrefl _ ht
  · exact absurd h (not_le.mpr ht)

theorem singular_point_unique_place_order_two {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place5 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : curve2.OnePlacePlaneModel F a b c x y P)
    (p : Fin 2 → k) (hp : curve2.IsSingularPoint3 (curve2.planeCurvePolynomial a b c) p) :
    (∃ Q : Place5 k F, ∀ i, Q.OrderAtLeast3 1 (![x, y] i - algebraMap k F (p i))) ∧
    ∀ Q : Place5 k F, (∀ i, Q.OrderAtLeast3 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ Q' : Place5 k F, (∀ i, Q'.OrderAtLeast3 1 (![x, y] i - algebraMap k F (p i))) → Q' = Q) →
      ∀ i, Q.OrderAtLeast3 2 (![x, y] i - algebraMap k F (p i)) := by
  have hxa : P.order3 x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.order3 y < 0 := by rw [hIs.pole.2]; omega
  have hxy : ∀ Q : Place5 k F, Q.OrderAtLeast3 0 x → Q.OrderAtLeast3 0 y := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (not_regular_of_pole Q hxa)
    · exact (hIs.reg Q hQP).2
  have hyx : ∀ Q : Place5 k F, Q.OrderAtLeast3 0 y → Q.OrderAtLeast3 0 x := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (not_regular_of_pole Q hyb)
    · exact (hIs.reg Q hQP).1
  have hc := leading_coeff_ne_zero_of_presentation hL ha hb hab hIs
  obtain ⟨hm1, hm1Prop⟩ := polyInVar_one_monic_natDegree (a := a) (b := b) c
  obtain ⟨hm0, hm0Prop⟩ := polyInVar_zero_normalized_monic (a := a) c (by omega) (by omega) hc
  have hpx := degree_eq_of_unique_pole hL P x a (by omega) hIs.pole.1 fun Q hQ => (hIs.reg Q hQ).1
  have hpy := degree_eq_of_unique_pole hL P y b (by omega) hIs.pole.2 fun Q hQ => (hIs.reg Q hQ).2
  have heq : MvPolynomial.aeval ![x, y] (curve2.planeCurvePolynomial a b c) = 0 := hIs.eq
  have hX := vanishing_order_two_of_pderiv_zero hL 0 1 (by decide) ![x, y] (curve2.planeCurvePolynomial a b c) heq hm1
    (by rw [hm1Prop]; simpa using hpx.symm) (by simpa using hIs.gen) (by simpa using hxy)
    (by simpa using ne_const_of_pole hL P hxa) p hp.1
  have hY := vanishing_order_two_of_pderiv_zero hL 1 0 (by decide) ![x, y]
    (MvPolynomial.C (c (b, 0))⁻¹ * curve2.planeCurvePolynomial a b c) (by rw [map_mul, heq, mul_zero]) hm0
    (by rw [hm0Prop]; simpa using hpy.symm) (by rw [Set.pair_comm]; simpa using hIs.gen)
    (by simpa using hyx) (by simpa using ne_const_of_pole hL P hyb) p
    (by rw [map_mul, hp.1, mul_zero])
  refine ⟨hX.1, fun Q hQ hu i => ?_⟩
  fin_cases i
  · exact hX.2 Q hQ hu (hp.2 1)
  · refine hY.2 Q hQ hu ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, hp.2 0, mul_zero]

end ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus
