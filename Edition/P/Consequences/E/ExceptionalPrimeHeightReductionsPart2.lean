/- Reading edition
Combines a polynomial bound for exceptional primes with estimates for j-invariant heights
and sums over exceptional primes to derive conditional bounds over number fields.
-/

module
public import P.Consequences.S.SingleAndPairedJHeightEstimatesPart2
public import P.Consequences.L.LargePrimeThresholdConsequencesPart3
public import P.Consequences.P.PolynomialBoundFromLogarithmicHeightPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem exceptional_j_prime_bound (c γ : ℕ) (hE : ExceptionalPrimePolynomialBound c γ) (hC : JHeightBoundOfSmallExceptionalPlaces)
    (hS : ExceptionalJPrimeSumBound) : LargePrimeGaloisImageBound c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ hExpFactor hp hp'
  by_contra hPowLe
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, hThousand, hM2, hEstimate4⟩ := large_prime_threshold_consequences hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hHeight := jHeight_from_truncated_prime_sum hC F κ a hκ₁ hκ ha habc (jInv2 W) p hp hEstimate4
    (hS F W (Classical.arbitrary _) p _ hΔ (hExpFactor _) hp hThousand hM hM2 hPowLe)
  have hh : 0 ≤ ht (jInv2 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := polynomial_lt_of_log_height_bound hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ hExpFactor hp hPowLe
  linarith

theorem combined_exceptional_bound (c γ : ℕ) (hE : ExceptionalPrimePolynomialBound c γ)
    (hCE : TorsionPrimePolynomialBound c γ) (hR : JRadicalBound) (hC : JHeightBoundOfSmallExceptionalPlaces)
    (hS : ExceptionalJPrimeSumBound)
    (hCP : PairedJPrimeSumBound) (hDegBound16 : LargePrimeGaloisImageReduction) (hSat2 : IsogenyOfBaseFieldLatticeMap) :
    LargePrimeCurvePairImplication c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ hDisc hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hOneFortyFour, hThousand, hM2, hEstimate4⟩ := large_prime_threshold_consequences hd hκ₁ hκ ha hp'
  by_cases hnl : HasNoNonzeroLatticeMap W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hHeight := pair_jHeight_from_truncated_prime_sum hR F κ a hκ₁ hκ ha habc (jInv2 W₁) (jInv2 W₂) p hp hEstimate4
      (hCP F W₁ W₂ p _ hΔ₁ hDisc hnl hp hThousand hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv2 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv2 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := polynomial_lt_of_log_height_bound hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ hDisc hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact hSat2 F W₁ W₂ hΔ₁ hDisc (hDegBound16 F W₁ W₂ p hΔ₁ hDisc hp hOneFortyFour hcong hnl fun hExpFactor ↦
      exceptional_j_prime_bound c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ hExpFactor hp hp')

end ArithmeticResults
