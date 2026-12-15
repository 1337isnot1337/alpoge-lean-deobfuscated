/- Reading edition
Transfers the derivative resultant to the rationals to prove nonvanishing for separable
polynomials and obtains an integral polynomial Bézout identity for the resultant.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

namespace NonzeroDerivativeResultantBezout

theorem map_derivative_resultant_rat (f : ℤ[X]) :
    Int.castRingHom ℚ (f.resultant (derivative f) f.natDegree (f.natDegree - 1)) =
      (f.map (Int.castRingHom ℚ)).resultant (derivative (f.map (Int.castRingHom ℚ))) := by
  have hIndexWeightEq : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative, hIndexWeightEq]

theorem derivative_resultant_ne_zero (f : ℤ[X]) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
  intro h
  have h' := map_derivative_resultant_rat f
  rw [h, map_zero] at h'
  exact resultant_ne_zero _ _ hsep h'.symm

end NonzeroDerivativeResultantBezout

open NonzeroDerivativeResultantBezout in
theorem derivative_resultant_bezout : NonzeroDerivativeResultantBezout := by
  intro f hsep hIndexWeightEq
  refine ⟨derivative_resultant_ne_zero f hsep, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1) f
    (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl (by omega))
  exact ⟨p, q, by rw [mul_comm p, mul_comm q, h]⟩

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
