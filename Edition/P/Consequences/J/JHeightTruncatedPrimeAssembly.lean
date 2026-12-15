/- Reading edition
Derives single and pair j-invariant height bounds from truncated prime sums and combines
them with a large-prime numerical inequality to prove conditional height and
congruent-curve assembly theorems.
-/

module
public import P.Consequences.S.SingleAndPairedJHeightAssemblyPart2
public import P.Consequences.J.JRadicalAndExceptionalPlaceBoundsPart2
public import P.Consequences.H.HeightOfIntegerDivision
public import P.Consequences.P.PoleOrderPlacesHeightBoundPart2
public import P.Consequences.T.TruncatedJPrimeSumComparisonPart2
public import P.Consequences.E.ExceptionalPlaceSumComparisonPart2
public import P.Consequences.S.SingleAndCoupledHeightEstimatesPart2
public import P.Consequences.A.AtypicalCoverFourthRootBounds
public import P.Consequences.E.ExplicitHeightBoundAmplificationPart2
public import P.Consequences.P.PowerLogFourthRootBoundPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem large_prime_quarter_pow_gt_bound {d : ℕ} (hd : 1 ≤ d) {D κ c h : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℕ} (hprime : p.Prime)
    (hp : explicitDegreeBound d D κ c < p) (hH : h + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)) :
    ¬ (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * heightDiscriminantFactor d D h * (h + log p ^ 3) := by
  intro hF
  obtain ⟨-, -, -, hThresholdBound3⟩ := prime_bounds_of_atypical_cover_threshold hd hD hκ₁ hκ hc hp
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := one_le_log_prime_of_growth hprime hη₁ hThresholdBound3
  have hY : 1 ≤ ((1 + c) / (1 - 5 * κ / 6)) ^ 2 :=
    one_le_pow₀ ((one_le_div hη).2 (by linarith))
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdLe : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd₁ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hX' : (d : ℝ) ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    calc (d : ℝ) = d * 1 * 1 * 1 := by ring
      _ ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by gcongr
  have hX : 10 ^ 50 * (d : ℝ) ≤
      10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    nlinarith
  have hMain := explicit_power_bound_of_height_le hd hD hc hη hη₁ hh hL hH
  have hPowLog := pow_mul_log_pow_lt_fourth_root hd hX (p := p) hp
  linarith

theorem jHeight_from_truncated_prime_sum (hC : JHeightBoundOfSmallExceptionalPlaces) : JHeightFromTruncatedPrimeSum := by
  intro F _ _ κ c hκ₁ hκ hc habc j p hp hThresholdBound3 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := one_le_log_prime_of_growth hp hη₁ hThresholdBound3
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := ht_nat_cast (F := F) 1728
        push_cast at h
        rw [h]
    have hAux := log_1728_lt_eight2
    rw [le_div_iff₀ hη]
    have hHtBound : (ht j + 1) * (1 - 5 * κ / 6) ≤ 9 := by nlinarith
    nlinarith
  · obtain ⟨hjNe9, hj₁⟩ := not_or.1 hj
    have hM : 0 < ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hw := sum_le_truncated_j_prime_sum j p ⌈8 / (1 - 5 * κ / 6)⌉₊
    have hS' := scaled_error_le_eta_mul_height hη hh (by linarith) hThresholdBound3 hS
    have hKappa := kappa_ceiling_contraction_bound hκ₁ hκ
    have hinv : (0 : ℝ) ≤ 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) := by positivity
    have h2 : (2 : ℝ) / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) =
        2 * (1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ)) := by ring
    have hε : 0 < (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    have hmono : 5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 ≤
        5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) := by
      rw [h2]
      linarith
    have hlt : κ * (5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4) < 1 := by
      calc _ ≤ κ * (5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) :=
            mul_le_mul_of_nonneg_left hmono (by linarith)
        _ ≤ 1 - 3 * (1 - 5 * κ / 6) / 5 := hKappa
        _ < 1 := by linarith
    have hb := hC F κ c habc (by linarith) j (6 * p) ⌈8 / (1 - 5 * κ / 6)⌉₊
      ((1 - 5 * κ / 6) / 10 ^ 4)
      hjNe9 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) hM (hw.trans hS') hlt
    exact single_height_log_bound hκ₁ hκ hc hL hb

private lemma jHeight_le_pair_truncated_sum (hR : JRadicalBound) {F : Type} [Field F] [NumberField F]
    {κ c : ℝ} (habc : HeightRadicalBound2 F κ c) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (j j' : F) {p M : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) :
    ht j ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j + truncatedPairJPrimeSum M p j j' +
      normalizedLogNormSum3 {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v j' ≤ -(M : ℤ)} + 2 * log 1728) + c +
        log 1728 := by
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hP : 0 ≤ truncatedPairJPrimeSum M p j j' :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hQ : 0 ≤ normalizedLogNormSum3 {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v j' ≤ -(M : ℤ)} :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hLogNonneg : 0 ≤ log ((6 * p : ℕ) : ℝ) := log_natCast_nonneg _
  have hl : 0 ≤ log (1728 : ℝ) := log_nonneg (by norm_num)
  have hExpNonneg : (0 : ℝ) ≤ 5 / 6 + 1 / (M : ℝ) := by positivity
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := ht_nat_cast (F := F) 1728
        push_cast at h
        rw [h]
    have : 0 ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        truncatedPairJPrimeSum M p j j' +
          normalizedLogNormSum3 {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v j' ≤ -(M : ℤ)} + 2 * log 1728) := by
      have := mul_nonneg hExpNonneg hh
      positivity
    linarith
  · obtain ⟨hjNe9, hj₁⟩ := not_or.1 hj
    have hJ1728 := ht_le_ht_div_nat_add_log j 1728 (by norm_num)
    push_cast at hJ1728
    have hx₀ : j / 1728 ≠ 0 := div_ne_zero hjNe9 (by norm_num)
    have hx₁ : j / 1728 ≠ 1 := fun h ↦ hj₁ ((div_eq_one_iff_eq (by norm_num)).1 h)
    have ha := habc (j / 1728) hx₀ hx₁
    have hr := hR F j (6 * p) M hjNe9 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) (by omega)
    have hw := special_places_le_pair_sum j j' p M hM
    have : logarithmicRadical2 (j / 1728) ≤ log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        truncatedPairJPrimeSum M p j j' +
          normalizedLogNormSum3 {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v j' ≤ -(M : ℤ)} +
          2 * log 1728 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

theorem pair_jHeight_from_truncated_prime_sum (hR : JRadicalBound) : PairJHeightFromTruncatedPrimeSum := by
  intro F _ _ κ c hκ₁ hκ hc habc j₁ j₂ p hp hThresholdBound3 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := one_le_log_prime_of_growth hp hη₁ hThresholdBound3
  have hh₁ : 0 ≤ ht j₁ := div_nonneg (Height.zero_le_logHeight₁ j₁) (Nat.cast_nonneg _)
  have hh₂ : 0 ≤ ht j₂ := div_nonneg (Height.zero_le_logHeight₁ j₂) (Nat.cast_nonneg _)
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hP := scaled_error_le_eta_mul_height hη (add_nonneg hh₁ hh₂) (by linarith) hThresholdBound3 hS
  have hb₁ := jHeight_le_pair_truncated_sum hR habc (by linarith) hc j₁ j₂ hp hM
  have hb₂ := jHeight_le_pair_truncated_sum hR habc (by linarith) hc j₂ j₁ hp hM
  rw [truncatedPairJPrimeSum_comm] at hb₂
  exact coupled_height_log_bound hκ₁ hκ hc hL hh₁ hh₂ hP (deep_pole_places_bound_le_height_div j₁ hM)
    (deep_pole_places_bound_le_height_div j₂ hM) hb₁ hb₂

private lemma one_le_finrank_and_abs_discr (F : Type) [Field F] [NumberField F] :
    1 ≤ finrank ℚ F ∧ (1 : ℝ) ≤ |(discr F : ℝ)| := by
  refine ⟨Module.finrank_pos, ?_⟩
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem combine_single_jHeight_estimates : CombineSingleJHeightEstimates := by
  intro hH hS hCond F _ _ κ c hκ₁ hκ hc habc W σ p hΔ hNoCM hp hp'
  by_contra hPowLe
  obtain ⟨hd, hD⟩ := one_le_finrank_and_abs_discr F
  obtain ⟨-, hPrimeLarge2, hM2, hThresholdBound3⟩ := prime_bounds_of_atypical_cover_threshold hd hD hκ₁ hκ hc hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hLogBound60 := hH F κ c hκ₁ hκ hc habc (jInv2 W) p hp hThresholdBound3
    (hS F W σ p _ hΔ hNoCM hp hPrimeLarge2 hM hM2 hPowLe)
  have hh : 0 ≤ ht (jInv2 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + c) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  exact large_prime_quarter_pow_gt_bound hd hD hκ₁ hκ hc hh hp hp' (by linarith) (hCond F W σ p hΔ hNoCM hp hPowLe)

theorem combine_pair_jHeight_estimates : CombineSingleAndPairedJHeightBounds := by
  intro hGrowth2 hFAuxiliary hCP hProductAux hDegBound hSat F _ _ κ c hκ₁ hκ hc habc W₁ W₂ p hΔ₁ hDisc hp hp' hcong
  obtain ⟨hd, hD⟩ := one_le_finrank_and_abs_discr F
  obtain ⟨hMFirst, hPrimeLarge2, hM2, hThresholdBound3⟩ := prime_bounds_of_atypical_cover_threshold hd hD hκ₁ hκ hc hp'
  by_cases hnl : HasNoNonzeroLatticeMap W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hLogBound60 := hProductAux F κ c hκ₁ hκ hc habc (jInv2 W₁) (jInv2 W₂) p hp hThresholdBound3
      (hCP F W₁ W₂ p _ hΔ₁ hDisc hnl hp hPrimeLarge2 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv2 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv2 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    exact large_prime_quarter_pow_gt_bound hd hD hκ₁ hκ hc (add_nonneg hh₁ hh₂) hp hp' (by linarith)
      (hFAuxiliary F W₁ W₂ p _ hΔ₁ hDisc hnl hp hcong rfl)
  · exact hSat F W₁ W₂ hΔ₁ hDisc (hDegBound F W₁ W₂ p hΔ₁ hDisc hp hMFirst hcong hnl fun hNoCM ↦
      hGrowth2 F κ c hκ₁ hκ hc habc W₁ (Classical.arbitrary _) p hΔ₁ (hNoCM _) hp hp')

end ArithmeticResults
