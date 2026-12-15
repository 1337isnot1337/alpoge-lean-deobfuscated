/- Reading edition
Uses separability, degree and evaluation of the rising factorial polynomial to transfer a
polynomial radical estimate to products of consecutive positive integers.
-/

module
public import P.Arithmetic.P.PolynomialRadicalAndPrimePartEstimates

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace IntervalRadicalFromPolynomial

open Polynomial StatementData

def shiftedRisingFactorial (k : ℕ) : ℤ[X] := ∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1))

theorem rising_factorial_separable_rat (k : ℕ) : ((shiftedRisingFactorial k).map (Int.castRingHom ℚ)).Separable := by
  have h : (shiftedRisingFactorial k).map (Int.castRingHom ℚ) =
      ∏ l ∈ Finset.range k, (X - C (-((l : ℚ) + 1))) := by
    simp [shiftedRisingFactorial, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, Polynomial.separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  exact_mod_cast (by linarith : (x : ℚ) = y)

theorem rising_factorial_natDegree (k : ℕ) : (shiftedRisingFactorial k).natDegree = k := by
  rw [shiftedRisingFactorial, Polynomial.natDegree_prod_of_monic _ _ (fun l _ => monic_X_add_C _)]
  rw [Finset.sum_congr rfl fun l _ => natDegree_X_add_C _]
  simp

theorem prod_range_shift_eq_prod_Ioc (n k : ℕ) :
    ∏ l ∈ Finset.range k, (n + l + 1) = ∏ m ∈ Finset.Ioc n (n + k), m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← add_assoc, Finset.prod_Ioc_succ_top (Nat.le_add_right n k)]

theorem rising_factorial_eval_eq_prod_Ioc (n k : ℕ) :
    (shiftedRisingFactorial k).eval (n : ℤ) = ((∏ m ∈ Finset.Ioc n (n + k), m : ℕ) : ℤ) := by
  rw [← prod_range_shift_eq_prod_Ioc, shiftedRisingFactorial, Polynomial.eval_prod]
  push_cast
  simp [add_assoc]

theorem one_le_real_natural_radical (m : ℕ) : (1 : ℝ) ≤ (abcRadical m : ℝ) := by
  have h : 0 < abcRadical m := by
    unfold abcRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

end IntervalRadicalFromPolynomial

open IntervalRadicalFromPolynomial

theorem interval_radical_of_poly_radical : IntervalRadicalFromPolynomial := by
  intro hCoeff R hR k hk j n hn
  have hProdBound := one_le_real_natural_radical (∏ m ∈ Finset.Ioc n (n + k), m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rcases Nat.lt_or_ge k 2 with hKCases | hKCases
  · have hKEqOne : (k : ℝ) = 1 := by exact_mod_cast (show k = 1 by omega)
    have hle : (n : ℝ) ^ ((k : ℝ)     - 1 - 1 / ((j : ℝ) + 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hn1
      have : (0 : ℝ) ≤ 1 / ((j : ℝ)   + 1) := by positivity
      linarith
    have hRNonneg : (0 : ℝ) ≤ R k (Nat.factorial (k + 1)) j := by positivity
    refine le_trans hle ?_
    nlinarith
  · have hNNeZero : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpos : 0 < ∏ m ∈ Finset.Ioc  n (n + k), m :=
      Finset.prod_pos fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
    have hEvalNeZero : (shiftedRisingFactorial k).eval (n : ℤ) ≠ 0 := by
      rw [rising_factorial_eval_eq_prod_Ioc]; exact_mod_cast hpos.ne'
    have hTwoLeDeg : 2 ≤ (shiftedRisingFactorial k).natDegree := by rw [rising_factorial_natDegree]; exact hKCases
    have h := hR (shiftedRisingFactorial k) (rising_factorial_separable_rat k) hTwoLeDeg (Nat.factorial (k + 1))
      (hCoeff k) j n hNNeZero hEvalNeZero
    rw [rising_factorial_eval_eq_prod_Ioc, Int.natAbs_natCast, rising_factorial_natDegree] at h
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [habs] at h
    have hr0 : (0 : ℝ) ≤ (StatementData.abcRadical (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ) := by positivity
    nlinarith

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
