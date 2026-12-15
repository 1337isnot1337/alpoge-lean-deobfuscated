/- Reading edition
Combines disjoint prime supports, periodicity and coprime residue averaging to prove
multiplicativity of the weighted coefficients and evaluate them at zero and one.
-/

module

public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open Real

private theorem coprime_factorization_disjoint {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

private theorem sieve_coeff_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    signedWeight (m * n) A B = signedWeight m A B * signedWeight n A B := by
  rw [signedWeight, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (coprime_factorization_disjoint h)]
  rfl

private theorem global_weight_mul_of_coprime (f : ℕ → ℤ → ℤ → ℕ) {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    discriminantScale2 f (m * n) A B = discriminantScale2 f m A B * discriminantScale2 f n A B := by
  rw [discriminantScale2, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (coprime_factorization_disjoint h)]
  rfl

private theorem weighted_sieve_integrand_periodic (hper : GlobalSievePeriodicity) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : IsStableAtTwoAndThree f) (n : ℕ) :
    IsPeriodicMod (n ^ 6) fun A B =>
      (signedWeight n A B : ℝ) * discriminantScale2 f n A B ^ ((5 : ℝ) / 6) := by
  intro A B A' B' hA hB
  dsimp only
  push_cast at hA hB
  obtain ⟨hs, hFourK⟩ := hper f hf n A B A' B' hA hB
  by_cases h0 : signedWeight n A B = 0
  · simp [h0, ← hs]
  · rw [hs, hFourK h0]

theorem coeff_multiplicative_of_periodicity : MultiplicativityFromResidueAverages := by
  intro hCircleAverage hper hBounded3 f hf
  refine ⟨by simp [weightedResidueAverage, residuePairAverage], by simp [weightedResidueAverage, residuePairAverage, signedWeight,
    discriminantScale2], fun m n hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(Nat.coprime_zero_left _).mp hmn, weightedResidueAverage, residuePairAverage]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Nat.coprime_zero_right _).mp hmn, weightedResidueAverage, residuePairAverage]
  calc weightedResidueAverage f (m * n)
      = residuePairAverage (m ^ 6 * n ^ 6) fun A B =>
          ((signedWeight m A B : ℝ) * discriminantScale2 f m A B ^ ((5 : ℝ) / 6)) *
            ((signedWeight n A B : ℝ) * discriminantScale2 f n A B ^ ((5 : ℝ) / 6)) := by
        rw [weightedResidueAverage, mul_pow]
        congr 1
        funext A B
        rw [sieve_coeff_mul_of_coprime hmn, global_weight_mul_of_coprime f hmn, Int.cast_mul,
          mul_rpow ((hBounded3 f m A B).2 hm).1.le ((hBounded3 f n A B).2 hn).1.le]
        ring
    _ = weightedResidueAverage f m * weightedResidueAverage f n :=
        hCircleAverage _ _ _ _ (pow_pos hm 6) (pow_pos hn 6) (hmn.pow 6 6)
          (weighted_sieve_integrand_periodic hper hf m) (weighted_sieve_integrand_periodic hper hf n)

end ArithmeticResults.ConductorCount2
