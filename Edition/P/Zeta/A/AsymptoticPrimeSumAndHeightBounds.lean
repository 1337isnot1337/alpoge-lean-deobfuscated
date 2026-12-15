/- Reading edition
Proves two large-parameter inequalities for an auxiliary setup structure, bounding a
weighted finite sum by a quadratic in x and bounding a polynomial-logarithmic term in Z by
h.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.P.PrimeLogSumEstimates
public import P.Zeta.E.ElementaryLogAbsorptionBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.weighted_prime_sum_le_a0_x_sq :
    ∀ (β₀ A a : ℝ) (K₀ Q cH windowProfileFamily2 bound5 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p ≤ Support2.a₀ * Support2.x ^ 2 := by
  intro β₀ A a K₀ Q cH windowProfileFamily2 bound5 upperExponent c B
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 + 2 * (|G| + 1) := ⟨_, rfl⟩
  have hKNonneg : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨x₁, hx₁⟩ := eventually_exp_le_and_log_pow_le (2 * k * (1 + k))
  refine ⟨x₁, fun Support2 R hx => ?_⟩
  obtain ⟨he, hK⟩ := hx₁ Support2.x hx
  have hx0 : 0 < Support2.x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hx1 : 1 ≤ Support2.x := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have hOneLeLogX : 1 ≤ Real.log Support2.x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hHNonneg : 0 ≤ Support2.h := le_trans (pow_nonneg (by linarith [R.hundred_le]) _) R.hZPowLeH
  have ha₀ : 0 ≤ Support2.a₀ := mul_nonneg hHNonneg hx0.le
  have hsum : ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p =
      ((Support2.exponentBound : ℝ) * Support2.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := by
    calc ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p =
        ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * (fun n : ℕ => (Support2.exponentBound : ℝ) * Support2.a₀ / n) (p.1.P : ℕ) := rfl
      _ = ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log P * (fun n : ℕ => (Support2.exponentBound : ℝ) * Support2.a₀ / n) P :=
            R.sum_logPrimeWeight_eq_prime_log_sum (fun n : ℕ => (Support2.exponentBound : ℝ) * Support2.a₀ / n)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ => by beta_reduce; ring
  have hOneLeQZeroSq : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.hqZeroPrime.pos
  have hS := sum_log_div_prime_le2 (R.q₀ ^ 2) K₀ hOneLeQZeroSq
  have hS0 : 0 ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P :=
    Finset.sum_nonneg fun P _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hLogQZeroSqBound : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ k * Real.log Support2.x := by
    have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
    have hlq : Real.log R.q₀ ≤ 1 + |G| * Real.log Support2.x := by
      have hle : (R.q₀ : ℝ) ≤ 2 * Support2.x ^ G := by rw [hG]; exact R.hLogQBound5
      calc Real.log R.q₀ ≤ Real.log (2 * Support2.x ^ G) := Real.log_le_log hQZeroPos hle
        _ = Real.log 2 + G * Real.log Support2.x := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
        _ ≤ 1 + |G| * Real.log Support2.x := by
            have h2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have h3 : G * Real.log Support2.x ≤ |G| * Real.log Support2.x :=
              mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)
            linarith
    rw [Nat.cast_pow, Real.log_pow]
    have : 0 ≤ |G| * Real.log Support2.x := mul_nonneg (abs_nonneg G) (by linarith)
    rw [hk]; push_cast; nlinarith
  have hLogQSqNonneg : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hPrimeLogSumBound : ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P ≤
      k * (1 + k) * Real.log Support2.x ^ 2 := by
    have hKMulLogXNonneg : 0 ≤ k * Real.log Support2.x := mul_nonneg hKNonneg (by linarith)
    calc _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := hS
      _ ≤ (k * Real.log Support2.x) * (1 + k * Real.log Support2.x) :=
          mul_le_mul hLogQZeroSqBound (by linarith) (by linarith) hKMulLogXNonneg
      _ ≤ k * (1 + k) * Real.log Support2.x ^ 2 := by
          have t : k * Real.log Support2.x ≤ k * Real.log Support2.x ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) hKNonneg
          nlinarith
  have hXLogSqBound : (Support2.exponentBound : ℝ) ≤ 2 * Support2.x * Real.log Support2.x ^ 2 := by
    have h0 : 0 ≤ Support2.x * Real.log Support2.x ^ 2 := by positivity
    have h1 : 1 ≤ Support2.x * Real.log Support2.x ^ 2 :=
      one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hOneLeLogX)
    have := Nat.ceil_lt_add_one h0
    unfold ZeroDensityData.exponentBound
    linarith
  calc ∑ p ∈ R.largePrimeSupport, Support2.w.logPrimeWeight p * Support2.scaledWeightPerPrime p
      = ((Support2.exponentBound : ℝ) * Support2.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := hsum
    _ ≤ (2 * Support2.x * Real.log Support2.x ^ 2 * Support2.a₀) * (k * (1 + k) * Real.log Support2.x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hXLogSqBound ha₀) hPrimeLogSumBound hS0
          (mul_nonneg (by positivity) ha₀)
    _ = Support2.a₀ * Support2.x * (2 * k * (1 + k) * Real.log Support2.x ^ 4) := by ring
    _ ≤ Support2.a₀ * Support2.x * Support2.x := mul_le_mul_of_nonneg_left hK (mul_nonneg ha₀ hx0.le)
    _ = Support2.a₀ * Support2.x ^ 2 := by ring

theorem RefinedSetup.polylog_Z_term_le_h :
    ∀ (C : ℝ) (β₀ A a : ℝ) (K₀ Q cH windowProfileFamily2 bound5 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      C * Support2.w.supportedSet * R.Z ^ 20 * Real.log (R.Z ^ 20 * (1 + doubleLowerThreshold R.chain2 R.supp +
          Support2.a₀ * Support2.x ^ 5 * Real.sqrt Support2.I) / (Support2.x * (1 + doubleLowerThreshold R.chain2 R.supp))⁻¹) ^ 2 + 10 ≤ Support2.h := by
  intro C β₀ A a K₀ Q cH windowProfileFamily2 bound5 upperExponent c B
  refine ⟨6000 * |C| + 2, fun Support2 R hx => ?_⟩
  have hx1 : 1 ≤ Support2.x := by have := abs_nonneg C; linarith
  have hx0 : 0 < Support2.x := by linarith
  have hOneLeExponent : 1 ≤ 4 * (a + 30) := by linarith [R.ha0_2]
  have hOneLeQZeroPow : 1 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)
  have hXPowLeZ : Support2.x ^ (4 * (a + 30)) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hOneLeQZeroPow) R.hZLower
  have hXLeZ : Support2.x ≤ R.Z := by
    calc Support2.x = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 hOneLeExponent
      _ ≤ R.Z := hXPowLeZ
  have hScaledAbsCLeZ : 6000 * |C| + 2 ≤ R.Z := le_trans hx hXLeZ
  have hDoubleThresholdNonneg : 0 ≤ doubleLowerThreshold R.chain2 R.supp := by
    unfold doubleLowerThreshold
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (R.chain2 p).residue_count_nonneg
  have hOneLeZ : 1 ≤ R.Z := by linarith [R.hundred_le]
  have hAbsLeZ : |Support2.w.supportedSet| ≤ R.Z := by
    rcases le_or_gt |Support2.w.supportedSet| 1 with h | h
    · linarith
    · calc |Support2.w.supportedSet| = |Support2.w.supportedSet| ^ 1 := (pow_one _).symm
        _ ≤ |Support2.w.supportedSet| ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        _ = Support2.w.supportedSet ^ 10 := Even.pow_abs (by decide) _
        _ ≤ R.Z := R.scale_le_S
  have hh : R.Z ^ (10 * upperExponent + 100) ≤ Support2.h :=
    le_trans (pow_le_pow_right₀ hOneLeZ (by omega)) R.hZPowLeH
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hSqrtILeI : Real.sqrt Support2.I ≤ Support2.I := by
    calc Real.sqrt Support2.I ≤ Real.sqrt ((Support2.I : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Support2.I := Real.sqrt_sq (by linarith)
  have hXSixthMulSqrtILeZ : Support2.x ^ 6 * Real.sqrt Support2.I ≤ R.Z := by
    calc Support2.x ^ 6 * Real.sqrt Support2.I ≤ Support2.x ^ 6 * Support2.x ^ a :=
          mul_le_mul_of_nonneg_left (le_trans hSqrtILeI Support2.index_le_pow) (by positivity)
      _ = Support2.x ^ ((6 : ℝ) + a) := by
          rw [Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.ha0_2])
      _ ≤ R.Z := hXPowLeZ
  exact large_h_absorbs_log_error C R.Z Support2.h (doubleLowerThreshold R.chain2 R.supp) Support2.x (Real.sqrt Support2.I) Support2.w.supportedSet upperExponent R.hundred_le hScaledAbsCLeZ hx1 hXLeZ
    hDoubleThresholdNonneg R.logHeight_le_bound hAbsLeZ hh (Real.sqrt_nonneg _) hXSixthMulSqrtILeZ

end ZetaTheory
