/- Reading edition
Combines discriminant, exceptional prime, height, and denominator estimates to exclude
Cartan normalizer primes exceeding 1000B(60d²) + A(d)⁶⁰⁰ for non-CM curves whose
j-invariant generates the field.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.E.ExplicitHeightConductorBounds
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.C.ContradictionFromHeightAndRamificationBounds

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData ArithmeticResults NumberField Real Module

theorem false_of_large_cartan_prime (hRadical5 : radicalDiscriminantHeightBound) (hHeightBound67 : discriminantRadicalBound)
    (hExceptional7 : ExceptionalJPrimeSumBound) (hJHeight : JHeightFromTruncatedPrimeSum) (hPrimeBound16 : primeBoundHypothesis (10 ^ 700) 120)
    (hFieldInfo : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      5 ≤ p → HasCartanNormalizerImage W p →
        ¬ GaloisImageContainsSL W p ∧ logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + 80)
    {A B : ℕ → ℕ} (hMono11 : Monotone A) (hA : ∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ FieldInequalityAt d (1 / 6) (A d))
    (hB : stableCyclicTorsionBound B) {K : Type} [Field K] [NumberField K] (V : WeierstrassCurve K) (p d : ℕ)
    (hV : IsNormalizerCartanSetup V p) (hp : p.Prime) (hDegLe107 : finrank ℚ K ≤ d)
    (hpd : 1000 * B (60 * d ^ 2) + A d ^ 600 < p) : False := by
  obtain ⟨hΔ, hcSpec, -, hVectorCondition⟩ := id hV
  have hFinrankPos6 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hOneLeD2 : 1 ≤ d := le_trans hFinrankPos6 hDegLe107
  have hA1 := (hA d).1
  have hOneLePow : 1 ≤ d ^ 7 := Nat.one_le_pow _ _ hOneLeD2
  have hALowerBound : 10 ^ 30 ≤ A d := le_trans (Nat.le_mul_of_pos_right _ hOneLePow) hA1
  have hAPos : 0 < A d := lt_of_lt_of_le (by norm_num) hALowerBound
  have hALeSq : A d ≤ A d ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA2 : A d ^ 2 ≤ A d ^ 600 := pow_le_pow_right₀ hAPos (by norm_num)
  have hpGtTenPowThirty : 10 ^ 30 < p := by omega
  have hFiveLe : 5 ≤ p := by omega
  have hpThreshold : 1000 ≤ p := by omega
  have hpGe288Sq : 288 ^ 2 ≤ p := by omega
  have hpGeTenPowForty : 10 ^ 40 ≤ p := by
    have hASqLower : (10 ^ 30) ^ 2 ≤ A d ^ 2 := Nat.pow_le_pow_left hALowerBound 2
    have : 10 ^ 40 ≤ (10 ^ 30) ^ 2 := by norm_num
    omega
  have hSixDLt : 6 * d < p := by
    have : d ≤ d ^ 7 := Nat.le_self_pow (by norm_num) _
    omega
  have hBLtP : 1000 * B (60 * d ^ 2) < p := by omega
  have hOneLeDReal : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD2
  have hALe : (10 : ℝ) ^ 30 * (d : ℝ) ^ 7 ≤ (A d : ℝ) := by exact_mod_cast hA1
  have hARealLower : (10 : ℝ) ^ 30 ≤ (A d : ℝ) := by exact_mod_cast hALowerBound
  have hPowLt : (A d : ℝ) ^ 600 < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left _ _) hpd)
  obtain ⟨-, hOneLeLog, -, hPowBound⟩ := log_bounds_of_large_parameters hOneLeDReal hALe hPowLt
  have hLogNonneg : 0 ≤ log (p : ℝ) := le_trans zero_le_one hOneLeLog
  obtain ⟨hLowerEstimate, hUpperEstimate⟩ := hFieldInfo K V p hΔ hp hFiveLe hVectorCondition
  have hMain := hRadical5 B hB K V p d hV hp hDegLe107 hpGeTenPowForty hSixDLt hBLtP
  have hh : 0 ≤ ht (jInv2 V) := ht_nonneg _
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have hD0 : 0 ≤ log |(discr K : ℝ)| := log_nonneg hD1
  have hLogDiscNonneg : 0 ≤ log (abcRadical (discr K).natAbs : ℝ) := by
    apply log_nonneg
    have : 0 < abcRadical (discr K).natAbs :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast this
  have hFinrankRealLower : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hFinrankPos6
  have hFinrankRealLeD : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hDegLe107
  have hdisc : log |(discr K : ℝ)| ≤
      d * log (abcRadical (discr K).natAbs) + (d : ℝ) ^ 2 * log d := by
    refine le_trans (hHeightBound67 K) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hFinrankRealLeD hLogDiscNonneg
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) hFinrankRealLeD 2)
        (log_le_log (by linarith) hFinrankRealLeD) (log_nonneg hFinrankRealLower) (by positivity)
  set c : ℝ := (A (finrank ℚ K) : ℝ) * (1 + log |(discr K : ℝ)|) with hc
  have hc0 : 0 ≤ c := by positivity
  have habc : HeightRadicalBound2 K (7 / 6) c := by
    have h := field_bound_of_height_conductor (hA (finrank ℚ K)).2
    rw [show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
    exact h
  let σ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
  have hEstimate := hExceptional7 K V σ p 288 hΔ (hcSpec σ) hp hpThreshold (by norm_num) hpGe288Sq hLowerEstimate
  have hη : (1 - 5 * (7 / 6 : ℝ) / 6) = 1 / 36 := by norm_num
  have hceil : ⌈(8 : ℝ) / (1 - 5 * (7 / 6 : ℝ) / 6)⌉₊ = 288 := by
    rw [hη]
    norm_num
  have hpQuarter : (10 : ℝ) ^ 40 * (log (p : ℝ) ^ 3 + 1) ≤
      (1 - 5 * (7 / 6 : ℝ) / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hη]
    have hSeventyTwo : (72 : ℝ) ≤ (A d : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hARealLower 2)
    have hLogCubeLe : log (p : ℝ) ^ 3 ≤ log (p : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeLog (by norm_num)
    have hOneLeLogFour : 1 ≤ log (p : ℝ) ^ 4 := one_le_pow₀ hOneLeLog
    have hX : 0 ≤ (10 : ℝ) ^ 40 * log (p : ℝ) ^ 4 := by positivity
    have hPowerMulLower := mul_le_mul_of_nonneg_right hSeventyTwo hX
    nlinarith
  have hBetaEstimate3 := hJHeight K (7 / 6) c (by norm_num) (by norm_num) hc0 habc (jInv2 V) p hp hpQuarter
    (by rw [hceil]; exact hEstimate)
  have hHtBound : ht (jInv2 V) + 1 ≤
      3600 * (1 + (A d : ℝ) * (1 + log |(discr K : ℝ)|)) * log (p : ℝ) := by
    rw [hη] at hBetaEstimate3
    have hmono : (A (finrank ℚ K) : ℝ) ≤ A d := by exact_mod_cast hMono11 hDegLe107
    have : c ≤ (A d : ℝ) * (1 + log |(discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    calc ht (jInv2 V) + 1 ≤ 100 * (1 + c) * log (p : ℝ) / (1 / 36) := hBetaEstimate3
      _ = 3600 * (1 + c) * log (p : ℝ) := by ring
      _ ≤ _ := by gcongr
  have himage : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + ht (jInv2 V)) ^ 120 := by
    have h := hPrimeBound16 K V p hΔ hcSpec hp hVectorCondition
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans h ?_
    gcongr
  exact false_of_large_prime_height_bounds (p := (p : ℝ)) (A := (A d : ℝ)) (d := (d : ℝ)) hOneLeDReal hALe hPowLt hh hHtBound
    hdisc hMain hUpperEstimate himage

end ArithmeticResults.DegreeTheory
