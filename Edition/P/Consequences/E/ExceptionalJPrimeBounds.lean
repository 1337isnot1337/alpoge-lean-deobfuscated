/- Reading edition
Combines j-height bounds with exceptional prime sum estimates over number fields to bound
relevant primes, then assembles several such inputs into a combined statement.
-/

module
public import P.Consequences.J.JHeightTruncatedPrimeAssembly
public import P.Consequences.L.LargePrimeThresholdConsequencesPart2
public import P.Consequences.P.PolynomialBoundFromLogarithmicHeightPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem exceptional_j_prime_bound (c γ : ℕ) (hE : ExceptionalPrimePolynomialBound c γ) (hC : JHeightBoundOfSmallExceptionalPlaces)
    (hS : ExceptionalJPrimeSumBound) : LargePrimeGaloisImageBound c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ hNoCM hp hp'
  by_contra hPowLe
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, hPrimeLarge2, hM2, hThresholdBound3⟩ := prime_bounds_of_threshold_lt hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hLogBound60 := jHeight_from_truncated_prime_sum hC F κ a hκ₁ hκ ha habc (jInv2 W) p hp hThresholdBound3
    (hS F W (Classical.arbitrary _) p _ hΔ (hNoCM _) hp hPrimeLarge2 hM hM2 hPowLe)
  have hh : 0 ≤ ht (jInv2 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := polynomial_lt_of_log_height_bound hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ hNoCM hp hPowLe
  linarith

theorem combined_exceptional_bound (c γ : ℕ) (hE : ExceptionalPrimePolynomialBound c γ)
    (hCE : TorsionPrimePolynomialBound c γ) (hR : JRadicalBound) (hC : JHeightBoundOfSmallExceptionalPlaces)
    (hS : ExceptionalJPrimeSumBound)
    (hSmallHeight2 : PairedJPrimeSumBound) (hGaloisImage2 : LargePrimeGaloisImageReduction) (hIsogeny2 : IsogenyOfBaseFieldLatticeMap) :
    LargePrimeCurvePairImplication c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ hDelta2 hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hMOne, hPrimeLarge2, hM2, hThresholdBound3⟩ := prime_bounds_of_threshold_lt hd hκ₁ hκ ha hp'
  by_cases hnl : HasNoNonzeroLatticeMap W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hLogBound60 := pair_jHeight_from_truncated_prime_sum hR F κ a hκ₁ hκ ha habc (jInv2 W₁) (jInv2 W₂) p hp hThresholdBound3
      (hSmallHeight2 F W₁ W₂ p _ hΔ₁ hDelta2 hnl hp hPrimeLarge2 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv2 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv2 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := polynomial_lt_of_log_height_bound hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ hDelta2 hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact hIsogeny2 F W₁ W₂ hΔ₁ hDelta2 (hGaloisImage2 F W₁ W₂ p hΔ₁ hDelta2 hp hMOne hcong hnl fun hNoCM ↦
      exceptional_j_prime_bound c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ hNoCM hp hp')

end ArithmeticResults
