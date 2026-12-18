/- Reading edition
Shows that entries of the Killing matrix have bounded height and that its integer
determinant has absolute value at most the doubly iterated bound F(F R).
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes

set_option autoImplicit false
namespace PureShimuraBounds2.M
open PureShimura2
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {D : Datum2} {R : ℕ} (s : isBoundedDatum D R)
include g s
theorem killing_matrix_entry_bounded (i j) : flagWeightsSatisfy (F R) (killingMatrix2 D.L ℂ i j) := by
  have := g.selectCoordinateBlock s.1
  have r : (D.n : ℤ) ≤ R := Int.ofNat_le.2 s.2.1.1
  have a : ∀ (f : Fin D.n → ℤ) (b : ℤ), 0 ≤ b → (∀ x, |f x| ≤ b) → |∑ x, f x| ≤ R * b := fun f b p h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => h x).trans (by
      rw [Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right r p))
  refine AlgebraicHeight.of_int_cast_abs_le ((a _ _ (by positivity) fun x => a _ (R * R) (by positivity) fun y => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 ..) (s.2.1.2 ..) (abs_nonneg _) (by positivity))).trans ?_) (by omega)
  exact_mod_cast (show R * (R * (R * R)) = R ^ 4 by ring).trans_le (g.pow R)
theorem killing_matrix_det_bounded : (killingMatrix2 D.L ℤ).det.natAbs ≤ F (F R) := by
  have := g.selectCoordinateBlock s.1
  have := s.2.1.1
  have := ((PureShimuraBounds2.K.everyAtom.algebraic_height_properties _ _ (g.bounded_det2 (killing_matrix_entry_bounded g s) (by rw [Fintype.card_fin]; omega))).2.2.2.2.2.2 ((killingMatrix2 D.L ℤ).det : ℤ)
    (((Int.castRingHom ℂ).map_det (killingMatrix2 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rwa [Rat.num_intCast, ← Int.natCast_natAbs, Nat.cast_le] at this
end PureShimuraBounds2.M
