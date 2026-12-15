/- Reading edition
Expresses squares with constant second difference two as values of a monic quadratic and
uses a bound on powerful values to force translated consecutive squares.
-/

module
public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
public import P.Consequences.M.MonicSeparabilityAndDiscriminant

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open Polynomial

private theorem is_powerful_sq (n : ℤ) : IsPowerful (n ^ 2) := fun _ hp hdvd =>
  pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd) 2

private theorem squares_eq_quadratic_of_second_diff (x : ℕ → ℤ) (M : ℕ)
    (hx : ∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) :
    ∀ i < M, x i ^ 2 = (i : ℤ) ^ 2 + (x 1 ^ 2 - x 0 ^ 2 - 1) * i + x 0 ^ 2
  | 0, _ => by ring
  | 1, _ => by push_cast; ring
  | i + 2, hi => by
    have h₀ := squares_eq_quadratic_of_second_diff x M hx i (by omega)
    have h₁ := squares_eq_quadratic_of_second_diff x M hx (i + 1) (by omega)
    push_cast at h₀ h₁ ⊢
    linear_combination hx i hi + 2 * h₁ - h₀

private theorem monic_powerful_bound_of_primitive {G : ℕ → ℕ} (hG : PrimitivePowerfulValueObstruction G) :
    MonicPowerfulValueObstruction G := by
  intro r hr f hfm hfd hFrameEstimate hPowBound8
  refine hG r f 1 hfm.isPrimitive (hfd ▸ hr) hfd.le
    ((monic_separable_iff_discr_ne_zero f hfm).mp hFrameEstimate) one_ne_zero (one_dvd _) fun i hi => ?_
  exact Or.inr fun p hp hpPow _ => hPowBound8 i hi p hp hpPow

private theorem square_rigidity_of_powerful_bound {G : ℕ → ℕ} (hG : MonicPowerfulValueObstruction G) :
    EventualConsecutiveSquares (G 2) := by
  intro M hM x hx
  have hsq := squares_eq_quadratic_of_second_diff x M hx
  generalize x 1 ^ 2 - x 0 ^ 2 - 1 = a at hsq
  generalize x 0 ^ 2 = b at hsq
  have hdeg : (X ^ 2 + C a * X + C b : ℤ[X]).degree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + C a * X + C b : ℤ[X]).Monic := by monicity!
  have hdisc : (X ^ 2 + C a * X + C b : ℤ[X]).discr = 0 := by
    by_contra h
    refine hG 2 one_le_two _ hmonic (natDegree_eq_of_degree_eq_some hdeg)
      ((monic_separable_iff_discr_ne_zero _ hmonic).2 h) fun i hi => ?_
    have := hsq i (by omega)
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [show (i : ℤ) ^ 2 + a * i + b = x i ^ 2 by linear_combination -this]
    exact is_powerful_sq _
  rw [discr_of_degree_eq_two hdeg] at hdisc
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hdisc
  norm_num at hdisc
  obtain ⟨c, rfl⟩ : Even a :=
    (Int.even_pow' two_ne_zero).mp ⟨2 * b, by linear_combination hdisc⟩
  have hb : b = c ^ 2 :=
    mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by linear_combination -hdisc)
  exact ⟨c, fun i hi => by rw [hsq i hi, hb]; ring⟩

theorem derive_powerful_and_square_bounds : PowerfulAndSquareSequenceReduction := fun _ hG =>
  have hP := monic_powerful_bound_of_primitive hG
  ⟨hP, square_rigidity_of_powerful_bound hP⟩

end ArithmeticResults.HomogeneousMap
