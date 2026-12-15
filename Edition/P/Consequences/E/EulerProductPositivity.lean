/- Reading edition
Shows each local factor away from 2 and 3 is at least 1, bounds finite products below by
the factors at 2 and 3, and concludes positivity of the Euler product.
-/

module
public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting Filter

private lemma local_factor_ge_one (hSeriesEval : LargePrimeSeriesEvaluation) (f : ℕ → ℤ → ℤ → ℕ) (p : Nat.Primes)
    (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) : 1 ≤ conductorLocalFactor f p := by
  have h5 : 5 ≤ (p : ℕ) := p.2.five_le_of_ne_two_of_ne_three h2 h3
  rw [conductorLocalFactor, ite_eq_right (by omega)]
  exact (hSeriesEval p h5).2.2

private lemma local_factor_prod_ge (hSeriesEval : LargePrimeSeriesEvaluation) (hEulerBounds : SmallPrimeEulerFactorBounds)
    (f : ℕ → ℤ → ℤ → ℕ) (two three : Nat.Primes) (h2 : (two : ℕ) = 2) (h3 : (three : ℕ) = 3)
    (s : Finset Nat.Primes) (hs : {two, three} ⊆ s) :
    smallPrimeEulerFactor f 2 * smallPrimeEulerFactor f 3 ≤ ∏ p ∈ s, conductorLocalFactor f p := by
  have hProdOne : 1 ≤ ∏ p ∈ s \ {two, three}, conductorLocalFactor f p := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact local_factor_ge_one hSeriesEval f p (fun h => hp.2.1 (Subtype.ext (h.trans h2.symm)))
      (fun h => hp.2.2 (Subtype.ext (h.trans h3.symm)))
  have hTwoNeThree : two ≠ three := ne_of_apply_ne (fun p : Nat.Primes => (p : ℕ)) (by omega)
  rw [← Finset.prod_sdiff hs, Finset.prod_pair hTwoNeThree, h2, h3, conductorLocalFactor, conductorLocalFactor,
    ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have hEulerTwoPos := (hEulerBounds f 2 (Or.inl rfl)).2.1
  have hEulerThreePos := (hEulerBounds f 3 (Or.inr rfl)).2.1
  exact le_mul_of_one_le_left (mul_pos hEulerTwoPos hEulerThreePos).le hProdOne

theorem euler_product_pos : MainConstantFromEulerFactors := by
  intro hMulCond hSeriesEval hEulerBounds hCases f hf
  obtain ⟨hmul, -⟩ := hMulCond f hf
  refine ⟨hmul, mul_pos ?_ ?_⟩
  · exact add_pos (hCases 1 (Or.inl rfl)).2.1 (hCases (-1) (Or.inr rfl)).2.1
  · have hEulerTwoPos := (hEulerBounds f 2 (Or.inl rfl)).2.1
    have hEulerThreePos := (hEulerBounds f 3 (Or.inr rfl)).2.1
    exact (mul_pos hEulerTwoPos hEulerThreePos).trans_le <| ge_of_tendsto hmul.hasProd <|
      (eventually_ge_atTop _).mono <|
        local_factor_prod_ge hSeriesEval hEulerBounds f ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ rfl rfl

end ArithmeticResults.ConductorCount2
