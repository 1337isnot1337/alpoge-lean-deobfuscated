/- Reading edition
Combines a determinant expansion and density identity with the main reduction to bound
summed prime-shift correlations of bucket weights by mass, damping and quadratic error
terms when the interval count vanishes.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.L.LeftInputFrobeniusReindexing
public import P.Zeta.P.PrimeShiftedPairingUpperBound
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.F.FirstVariableCoefficientProperties
public import P.Zeta.C.ClassSumOfSectorPieces
public import P.Zeta.F.FirstVariableIntegralBound
public import P.Zeta.E.EventualLogSquareDomination
public import P.Zeta.E.EventualExponentialTailBound
public import P.Zeta.F.FrobeniusLocalErrorSummation
public import P.Zeta.E.EmptyIndexNonnegativity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CorrelationBound

theorem sum_le_weighted_error_bound {ι κ : Type} [Fintype ι] (s : Finset κ) (lowerSeq weights11 corrTerm2 margin upperSeq : ι → ℝ) (wt slack6 : κ → ℝ)
    (idx localBound5 : κ → ι → ℝ) (I a₀ G n gain f fracTerm digitSumResidue D rateConst lq baseTerm errorTerm19 hLogRatioLe6 extraTerm4 NE t : ℝ)
    (hI : (Fintype.card ι : ℝ) = I) (hI0 : 0 ≤ I) (ha₀ : 0 < a₀) (hG : 0 < G) (ht : 0 < t)
    (hErrorNonneg22 : 0 ≤ errorTerm19) (hNENonneg : 0 ≤ NE) (hWeightsNonneg : ∀ b, 0 ≤ weights11 b) (hwt : ∀ p ∈ s, 0 ≤ wt p)
    (hCardLeI : ∀ b, lowerSeq b + weights11 b * margin b / G - digitSumResidue ≤ upperSeq b)
    (hLogSum5 : ∀ b, G * n * gain - corrTerm2 b - G * n * f * fracTerm ≤ margin b)
    (hScaleEstimate12 : ∀ b, upperSeq b = ∑ p ∈ s, wt p * idx p b)
    (hLowerSlack : ∀ p ∈ s, ∀ b, a₀ * idx p b - slack6 p ≤ localBound5 p b)
    (hApproxForMost : ∑ p ∈ s, wt p * ∑ b, localBound5 p b ≤
      D - rateConst * a₀ * ∑ b, weights11 b + errorTerm19 / 2 * a₀ * extraTerm4 + I * a₀ / (3 * t))
    (hr : lq - n * gain - baseTerm - errorTerm19 ≤ rateConst) (hLogBound28 : baseTerm + errorTerm19 + n * f * fracTerm ≤ hLogRatioLe6)
    (hce : digitSumResidue ≤ 1 / (3 * t)) (hfe : ∑ p ∈ s, wt p * slack6 p ≤ a₀ / (3 * t)) (hsq : extraTerm4 ≤ G * NE) :
    ∑ b, lowerSeq b ≤ D / a₀ - lq * ∑ b, weights11 b + ∑ b, (weights11 b * corrTerm2 b / G + hLogRatioLe6 * weights11 b) + G * errorTerm19 * NE + I / t := by
  have hSumNonneg7 : 0 ≤ ∑ b, weights11 b := Finset.sum_nonneg fun b _ => hWeightsNonneg b
  have hSwapSum : ∑ b, ∑ p ∈ s, wt p * localBound5 p b = ∑ p ∈ s, wt p * ∑ b, localBound5 p b := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hS1 : a₀ * ∑ b, upperSeq b ≤ ∑ p ∈ s, wt p * ∑ b, localBound5 p b + I * ∑ p ∈ s, wt p * slack6 p := by
    have e1 : a₀ * ∑ b, upperSeq b = ∑ b, ∑ p ∈ s, wt p * (a₀ * idx p b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hScaleEstimate12 b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ b, ∑ p ∈ s, wt p * (localBound5 p b + slack6 p) =
        ∑ p ∈ s, wt p * ∑ b, localBound5 p b + I * ∑ p ∈ s, wt p * slack6 p := by
      simp only [mul_add, Finset.sum_add_distrib, hSwapSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by linarith [hLowerSlack p hp b]) (hwt p hp)
  have hS2 : a₀ * ∑ b, upperSeq b ≤ D - rateConst * a₀ * ∑ b, weights11 b + errorTerm19 / 2 * a₀ * extraTerm4 + 2 * (I * a₀ / (3 * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hfe hI0
    have e : I * (a₀ / (3 * t)) = I * a₀ / (3 * t) := by ring
    linarith
  have hSumBound : ∑ b, upperSeq b ≤ D / a₀ - rateConst * ∑ b, weights11 b + errorTerm19 / 2 * extraTerm4 + 2 * (I / (3 * t)) := by
    refine le_of_mul_le_mul_left ?_ ha₀
    have e : a₀ * (D / a₀ - rateConst * ∑ b, weights11 b + errorTerm19 / 2 * extraTerm4 + 2 * (I / (3 * t))) =
        D - rateConst * a₀ * ∑ b, weights11 b + errorTerm19 / 2 * a₀ * extraTerm4 + 2 * (I * a₀ / (3 * t)) := by
      field_simp
    rw [e]
    exact hS2
  have hEachBound : ∀ b, lowerSeq b ≤ upperSeq b - n * gain * weights11 b + weights11 b * corrTerm2 b / G + n * f * fracTerm * weights11 b + digitSumResidue := by
    intro b
    have h2 : weights11 b * (G * n * gain - corrTerm2 b - G * n * f * fracTerm) ≤ weights11 b * margin b :=
      mul_le_mul_of_nonneg_left (hLogSum5 b) (hWeightsNonneg b)
    have h3 : weights11 b * (G * n * gain - corrTerm2 b - G * n * f * fracTerm) / G ≤ weights11 b * margin b / G :=
      div_le_div_of_nonneg_right h2 hG.le
    have e : weights11 b * (G * n * gain - corrTerm2 b - G * n * f * fracTerm) / G =
        n * gain * weights11 b - weights11 b * corrTerm2 b / G - n * f * fracTerm * weights11 b := by
      field_simp
    linarith [hCardLeI b]
  have hsum : ∑ b, lowerSeq b ≤ ∑ b, upperSeq b - n * gain * ∑ b, weights11 b + ∑ b, weights11 b * corrTerm2 b / G +
      n * f * fracTerm * ∑ b, weights11 b + I * digitSumResidue := by
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hEachBound b
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hI] at h
    linarith
  have hr' : (lq - baseTerm - errorTerm19) * ∑ b, weights11 b ≤ (rateConst + n * gain) * ∑ b, weights11 b :=
    mul_le_mul_of_nonneg_right (by linarith) hSumNonneg7
  have hl' : (baseTerm + errorTerm19 + n * f * fracTerm) * ∑ b, weights11 b ≤ hLogRatioLe6 * ∑ b, weights11 b := mul_le_mul_of_nonneg_right hLogBound28 hSumNonneg7
  have hMulLe : I * digitSumResidue ≤ I * (1 / (3 * t)) := mul_le_mul_of_nonneg_left hce hI0
  have hHalfBound : errorTerm19 / 2 * extraTerm4 ≤ G * errorTerm19 * NE := by
    have h1 : errorTerm19 / 2 * extraTerm4 ≤ errorTerm19 / 2 * (G * NE) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 ≤ G * errorTerm19 * NE := by positivity
    nlinarith
  have e1 : ∑ b, (weights11 b * corrTerm2 b / G + hLogRatioLe6 * weights11 b) = ∑ b, weights11 b * corrTerm2 b / G + hLogRatioLe6 * ∑ b, weights11 b := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : I / t = 3 * (I * (1 / (3 * t))) := by
    field_simp
  have hTwoMul : 2 * (I / (3 * t)) = 2 * (I * (1 / (3 * t))) := by ring
  rw [e1]
  linarith

open Classical in
theorem diagonal_form_eq_sum_over_large_primes {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
    (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (U : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) :
    primeCorrelation (frobeniusShare L) K₀ ((R.q₀ : ℝ) ^ 2) U f f =
      ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * singlePrimeCorrelation (p.1.1.P : ℕ) (R.L' p).Frame2 ((R.q₀ : ℝ) ^ 2) U f := by
  rw [primeCorrelation_eq_singlePrime_sum, R.sum_logPrimeWeight_eq_frobeniusShare_sum (fun P c => singlePrimeCorrelation P c ((R.q₀ : ℝ) ^ 2) U f)]
  have hfl : ⌊(R.q₀ : ℝ) ^ 2⌋₊ = R.q₀ ^ 2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl]

end CorrelationBound

open Classical in
theorem RefinedSetup.quantitative_approximation_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) (hR : ExistsIndependentSites L) (hC : ChebotarevEquidistributed (frobeniusShare L)) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      ∑ b, primeShiftCorrelation (frobeniusShare L) K₀ (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) ≤
        Support2.D / (Support2.h * Support2.x) - Real.log Support2.q * ∑ b, dampedMass (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) +
          ∑ b, (dampedMass (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) *
              mass2 (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log Support2.x ^ 2 * dampedMass (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b)) +
          Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q *
            ∑ ν, (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η)) + Support2.I / Real.sqrt Support2.x := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := RefinedSetup.exists_integral_lower_bound hH hR β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨C, hCK⟩ := hC K₀
  refine ⟨max c₁ c₂, fun bound5 hBound windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ bound5 (le_of_max_le_left hBound) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := hc₂ bound5 (le_of_max_le_right hBound) windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, hx₃⟩ := CorrelationBound.eventually_scale_sum_le_log_sq (L := L) β₀ A a K₀ Q cH windowProfileFamily2 bound5 upperExponent c B
  obtain ⟨x₄, hX4⟩ := CorrelationBound.eventually_exp_tail_le_inv_sqrt (L := L) β₀ A a K₀ Q cH windowProfileFamily2 bound5 upperExponent c B C
  obtain ⟨x₅, hX5⟩ := CorrelationBound.eventually_sum_local_error_le (L := L) β₀ A a K₀ Q cH windowProfileFamily2 bound5 upperExponent c B
  refine ⟨max (max x₁ x₂) (max (max x₃ x₄) (max x₅ 2)), fun Support2 R hx => ?_⟩
  have hxa : max x₁ x₂ ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hxb : max (max x₃ x₄) (max x₅ 2) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hx1 : x₁ ≤ Support2.x := le_trans (le_max_left _ _) hxa
  have hx2 : x₂ ≤ Support2.x := le_trans (le_max_right _ _) hxa
  have hx3 : x₃ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxb
  have hX4Le : x₄ ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxb
  have hX5Le : x₅ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxb
  have hTwoLeX : (2 : ℝ) ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxb
  have hFirst := hx₁ Support2 R hx1
  obtain ⟨hLowerSlack, -⟩ := hx₂ Support2 R hx2
  have hLogBound28 := hx₃ Support2 R hx3
  have hce := hX4 Support2 R hX4Le
  have hfe := hX5 Support2 R hX5Le
  have hOneLeX : (1 : ℝ) ≤ Support2.x := by linarith
  have hxpos : 0 < Support2.x := by linarith
  have hT : (1 : ℝ) ≤ Support2.sc.T := by linarith [Support2.sc.hundred_le_T]
  have hOneLePow : (1 : ℝ) ≤ Support2.sc.T ^ c := one_le_pow₀ hT
  have hh : (1 : ℝ) ≤ Support2.h := le_trans hOneLePow Support2.hSieve2.hPowLeH
  have ha₀ : 0 < Support2.a₀ := by
    show 0 < Support2.h * Support2.x
    exact mul_pos (by linarith) hxpos
  have hlo : 1 ≤ Support2.sc.lo :=
    le_trans (one_le_pow₀ (by nlinarith)) Support2.hSieve2.lamLower
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) Support2.hEtaLower4
  have hPos : 0 < R.agreeOn := div_pos hη (by exact_mod_cast R.hMZeroPos)
  have hE : (1 : ℝ) < (a + 12) * cH + 10 * (a + 8) := by
    have : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
    nlinarith [R.ha0_2]
  have hxq : Support2.x < R.q₀ := by
    calc Support2.x = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hE
      _ ≤ R.q₀ := R.hqZeroLower
  have hLogLt : Real.log Support2.x < Real.log R.q₀ := Real.log_lt_log hxpos hxq
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
  have hExpLe : Real.exp (2 * Real.log R.q₀) ≤ (R.q₀ : ℝ) ^ 2 := by
    rw [show 2 * Real.log R.q₀ = Real.log ((R.q₀ : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have hNonneg : ∀ c p, 0 ≤ frobeniusShare L c p := by
    intro c p
    unfold frobeniusShare
    split_ifs <;> positivity
  have hF := fun b => CorrelationBound.uniformization_properties R hOneLeX b
  have hWeightsNonneg : ∀ b, 0 ≤ dampedMass (Real.log Support2.x) (Support2.stepFiber b) := fun b =>
    Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg (Real.log_nonneg hOneLeX)
      fun u _ => mul_nonneg ((hF b).1 τ u) (Real.exp_pos _).le
  have hwt : ∀ p ∈ R.attachedLargePrimeSupport, 0 ≤ Support2.w.logPrimeWeight p.1 := fun p _ => by
    show 0 ≤ Real.log (p.1.1.P : ℕ) / Fintype.card Support2.w.D
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (∑ ν : Fin Support2.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ν, (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc (∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
          ∑ automorphism2 : L ≃ₐ[ℚ] L, (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η)) :=
          Finset.sum_le_sum fun τ _ => CorrelationBound.integral_firstVariable_sq_le hOneLeX ν τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key := CorrelationBound.sum_le_weighted_error_bound (ι := Fin Support2.I) (κ := R.supp) R.attachedLargePrimeSupport
    (fun b => primeShiftCorrelation (frobeniusShare L) K₀ (Real.log Support2.x) (Support2.stepFiber b))
    (fun b => dampedMass (Real.log Support2.x) (Support2.stepFiber b)) (fun b => mass2 (Real.log Support2.x) (Support2.stepFiber b))
    (fun b => ∑ τ, ∫ u in Real.log R.q₀..2 * Real.log R.q₀, gridWindowComplement R.agreeOn (Real.log R.q₀) Support2.sc.n (Support2.stepFiber b) τ u)
    (fun b => primeCorrelation (frobeniusShare L) K₀ ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.extendedProfile2 b) (R.extendedProfile2 b))
    (fun p => Support2.w.logPrimeWeight p.1)
    (fun p => 8 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * (R.L' p).bandScale ((R.L' p).index7 - (R.L' p).m₁) /
        (R.L' p).P * ((((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).bandWidth + 1 / (((R.L' p).N₁ : ℝ) - 1)))
    (fun p b => singlePrimeCorrelation (p.1.1.P : ℕ) (R.L' p).Frame2 ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.extendedProfile2 b))
    (fun p b => (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b))
    (Support2.I : ℝ) Support2.a₀ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) (Support2.sc.n : ℝ) (Real.log R.q₀) R.agreeOn
    (((Support2.K + 2 : ℕ) : ℝ) + 4)
    (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (Support2.sc.n : ℝ) ^ 2 * (((Support2.K + 2 : ℕ) : ℝ) + 1) *
      Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log Support2.x) / 10))
    Support2.D (R.r' * Real.log Q) (Real.log Support2.q) (3 * Real.log Support2.sc.lo) (Real.log Q) (Real.log Support2.x ^ 2)
    (∑ ν : Fin Support2.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u))
    (∑ ν, (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η))) (Real.sqrt Support2.x)
    (by simp) (Nat.cast_nonneg _) ha₀ (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.mpr hxpos) (Real.log_natCast_nonneg Q)
    (Finset.sum_nonneg fun ν _ => by positivity) hWeightsNonneg hwt
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact primeCorrelation_lower_bound_with_tail (frobeniusShare L) hNonneg K₀ C hCK hPos (Real.log_nonneg hOneLeX) hLogLt hExpLe (Support2.stepFiber b)
        (gridWindowComplement R.agreeOn (Real.log R.q₀) Support2.sc.n (Support2.stepFiber b)) h0 hn hs hst hj (complement_nonneg hn) (complement_le h0)
        (fun τ u hu => complement_eq_zero_outside hPos τ hu) (fun τ => complement_isStep hPos τ))
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact sum_integral_complement_ge hPos (Real.log_nonneg hOneLeX) hLogLt.le h0 hn hs hst hj)
    (fun b => CorrelationBound.diagonal_form_eq_sum_over_large_primes R _ _)
    (fun p _ b => by
      have h := ZeroDensityData2.correlation_sub_error_le_flattened (hLowerSlack p b) ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀)
      have hsum : (∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, R.S k.1) = R.extendedProfile2 b := by
        funext τ u
        simp only [Finset.sum_apply]
        exact CorrelationBound.bucket_S_sum_eq_add_complement R hOneLeX b τ u
      have hfb : (fun τ j => ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, (R.L' p).flat Support2.a₀ (R.S k.1) τ j) =
          R.flatCount p.1 p.2 b := by
        funext τ j
        exact (Finset.sum_subtype (Finset.univ.filter fun k => R.pieceBlock k = b) (fun k => by simp)
          (fun k => (R.L' p).flat Support2.a₀ (R.S k) τ j)).symm
      rw [hsum, hfb] at h
      exact h)
    hFirst (R.log_q_le_rPrime_log_Q hlo) hLogBound28 hce hfe hsq
  exact key

open Classical in
theorem ZeroDensityData.correlation_bound_of_I_eq_zero {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (Support2 : ZeroDensityData L β₀ A a c B) (hI : Support2.I = 0) (K₀ : ℕ)
    (C : ℝ) :
    ∑ b, primeShiftCorrelation (frobeniusShare L) K₀ (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) ≤
      Support2.D / (Support2.h * Support2.x) - Real.log Support2.q * ∑ b, dampedMass (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) +
        ∑ b, (dampedMass (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) *
            mass2 (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
          Real.log Support2.x ^ 2 * dampedMass (Real.log Support2.x) (bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b)) +
        C * ∑ ν, (Support2.num ν : ℝ) ^ 2 * Real.exp (-((Support2.start ν : ℝ) * Support2.η)) + Support2.I / Real.sqrt Support2.x := by
  have hN : Support2.N = 0 := by
    by_contra h
    have := (Support2.matrixBlock ⟨0, Nat.pos_of_ne_zero h⟩).isLt
    omega
  haveI : IsEmpty (Fin Support2.I) := by rw [hI]; infer_instance
  haveI : IsEmpty (Fin Support2.N) := by rw [hN]; infer_instance
  have hD := CorrelationBound.D_nonneg hN
  have hT : (1 : ℝ) ≤ Support2.sc.T := by linarith [Support2.sc.hundred_le_T]
  have hh : (1 : ℝ) ≤ Support2.h := le_trans (one_le_pow₀ hT) Support2.hSieve2.hPowLeH
  have hx : 0 < Support2.x := by
    have h1 := Support2.sc.one_le_n
    rw [Support2.hSieve2.n_eq] at h1
    exact Nat.ceil_pos.mp h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hI, Nat.cast_zero, zero_div, mul_zero, sub_zero,
    add_zero]
  exact div_nonneg hD (by positivity)

end ZetaTheory
