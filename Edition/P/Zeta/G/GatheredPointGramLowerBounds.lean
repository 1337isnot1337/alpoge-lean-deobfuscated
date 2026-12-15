/- Reading edition
Derives lower bounds for Gram pairings of gathered points with other gathered points,
local partition elements, and negative signed digit elements.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.Zeta.G.GatheredPointNormBound
public import P.Zeta.S.ShiftChainProfileSumBound
public import P.Zeta.G.GatheredPartitionPrimeDistance
public import P.Zeta.G.GatheredPairPrimeDistance
public import P.Zeta.S.SignedDigitPrimeDistance
public import P.ZeroEstimates.P.PathApproximationBoundsAndReduction
public import P.ZeroEstimates.L.LocalConePositivityAndGlobalGramBounds
public import P.ZeroEstimates.V.VanishingGramParameterInequality

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredGramLowerBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

theorem one_fifth_add_error_ratio_lt_one {T G e Λ d c : ℝ} (hT : 100 ≤ T) (hTCubedLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hc0 : 0 ≤ c) (hc : c ≤ T) (hPowDvdPow : 0 ≤ d) (hd : d ≤ T) :
    1 / 5 + d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) < 1 := by
  have hTPos4 : 0 < T := by linarith
  have hG : 100 ≤ G := by linarith
  have hGPos : 0 < G := by linarith
  have hELeOne : e ≤ 1 := le_trans he1 (by rw [div_le_one hTPos4]; linarith)
  have hS : G + 2 ≤ 2 * G := by linarith
  have hDLeG : d ≤ G := hd.trans hTCubedLeG
  have hCLeG : c ≤ G := hc.trans hTCubedLeG
  have hDMulLe : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ 10 * G ^ 4 / e := by
    have hA : 0 ≤ 2 * (G + 2) / e := div_nonneg (by linarith) he.le
    have hB : 2 * (G + 2) / e ≤ 4 * G / e := div_le_div_of_nonneg_right (by linarith) he.le
    have hC : c * (G + 2) ≤ G * (2 * G) := mul_le_mul hCLeG hS (by linarith) hGPos.le
    have hD : c * (G + 2) * (2 * (G + 2) / e) ≤ G * (2 * G) * (4 * G / e) :=
      mul_le_mul hC hB hA (mul_nonneg hGPos.le (by linarith))
    have hE : 0 ≤ G + G + c * (G + 2) * (2 * (G + 2) / e) :=
      add_nonneg (by linarith) (mul_nonneg (mul_nonneg hc0 (by linarith)) hA)
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 4 / e := by
      rw [le_div_iff₀ he]
      have h1 : G ^ 2 * e ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left hELeOne (sq_nonneg G)
      have h3 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ G * (G + G + G * (2 * G) * (4 * G / e)) :=
          mul_le_mul hDLeG (by linarith) hE hGPos.le
      _ = 2 * G ^ 2 + 8 * (G ^ 4 / e) := by ring
      _ ≤ 2 * G ^ 4 / e + 8 * (G ^ 4 / e) := by linarith
      _ = 10 * G ^ 4 / e := by ring
  have hPowEq : e ^ 2 / (16 * G) * (G / e) ^ 20 = G ^ 19 / (16 * e ^ 18) := by
    have he0 : e ≠ 0 := he.ne'
    have hGNeZero : G ≠ 0 := hGPos.ne'
    field_simp
  have hK1 : e ^ 2 / (16 * G) ≤ e ^ 2 / (8 * (G + 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)
  have hPowLeLambda : G ^ 19 / (16 * e ^ 18) ≤ e ^ 2 / (8 * (G + 2)) * Λ := by
    calc G ^ 19 / (16 * e ^ 18) = e ^ 2 / (16 * G) * (G / e) ^ 20 := hPowEq.symm
      _ ≤ e ^ 2 / (8 * (G + 2)) * (G / e) ^ 20 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ e ^ 2 / (8 * (G + 2)) * Λ := mul_le_mul_of_nonneg_left hΛ (div_nonneg (sq_nonneg e) (by linarith))
  have key : 2 * (10 * G ^ 4 / e) ≤ G ^ 19 / (16 * e ^ 18) := by
    have hq : 2 * (10 * G ^ 4 / e) = 20 * G ^ 4 / e := by ring
    rw [hq, div_le_div_iff₀ he (mul_pos (by norm_num) (pow_pos he 18))]
    have h1 : e ^ 17 ≤ 1 := pow_le_one₀ he.le hELeOne
    have h2 : (320 : ℝ) ≤ G ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 15)
    have h3 : 320 * e ^ 17 ≤ G ^ 15 := by nlinarith [pow_nonneg he.le 17]
    calc 20 * G ^ 4 * (16 * e ^ 18) = (320 * e ^ 17) * (G ^ 4 * e) := by ring
      _ ≤ G ^ 15 * (G ^ 4 * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hGPos.le 4) he.le)
      _ = G ^ 19 * e := by ring
  have hDenomPos : 0 < e ^ 2 / (8 * (G + 2)) * Λ :=
    lt_of_lt_of_le (div_pos (pow_pos hGPos 19) (mul_pos (by norm_num) (pow_pos he 18))) hPowLeLambda
  have hRatioLeHalf : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hDenomPos]
    linarith
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem gram_gather_gather_lower_bound {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (ha' : ShiftChainCondition w sc c B m' a') (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m' q') {X : SampleDomain → ResidueVector w.D q}
    {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X) (hX' : Uniform2 X') :
    -(sc.e * sc.T ^ 2) ≤ pairing2 (R.evalOrZero a q X) (R.evalOrZero a' q' X') := by
  have hT := sc.hundred_le_T
  have hTCubedLeG := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos4 : 0 < sc.T := by linarith
  have hELeHundredth : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos4 (by norm_num)]; linarith)
  obtain ⟨hCLogTNonneg, hIn, -⟩ := GatheredPointApproximation.normalized_model_identities ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_index_le_scale hCLogTNonneg
  have hxa := R.approx X ha hq hX
  have hApprox := R.approx X' ha' hq' hX'
  have hM := GatheredPairPrimeDistance.most_primes_gather_pair_dist_le R hc ha ha' hq hq' hX hX'
  have hScaleEstimate12 := one_fifth_add_error_ratio_lt_one hT hTCubedLeG he he1 sc.lambdaLe (by linarith [w.card_slotIndex.le, w.card_index_le_scale]) hCLogTNonneg
    (by positivity) hd
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.gram_lower_of_close_reductions hxa hApprox he hS1 hS1 hK0 sc.ω hIn hM hScaleEstimate12
  have hBoundD6 : √(8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2)))) = sc.e := by
    have hDenomNe7 : 8 * (sc.G + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNe7]]
    exact Real.sqrt_sq he.le
  rw [hBoundD6] at key
  have hx0 : 0 ≤ norm2 (R.evalOrZero a q X) := normOf_nonneg _
  have hNormNonneg : 0 ≤ norm2 (R.evalOrZero a' q' X') := normOf_nonneg _
  have hNormLeT : norm2 (R.evalOrZero a q X) ≤ sc.T := GatherAt.norm_gather_at_le_scale R hc ha hq hX
  have hNormLeT2 : norm2 (R.evalOrZero a' q' X') ≤ sc.T := GatherAt.norm_gather_at_le_scale R hc ha' hq' hX'
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + (norm2 (R.evalOrZero a' q' X') + sc.e) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hRadiusBound8 : r ^ 2 = (norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + (norm2 (R.evalOrZero a' q' X') + sc.e) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hRLeTwoT : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm2 (R.evalOrZero a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (norm2 (R.evalOrZero a' q' X') + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (2 * sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e / sc.T ^ 2 + 4 * sc.e) + sc.e) ^ 2 ≤
      (r + 15 * sc.e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hSqExpand3 : (r + 15 * sc.e) ^ 2 = r ^ 2 + 30 * (r * sc.e) + 225 * (sc.e * sc.e) := by ring
  have hRSq : r ^ 2 = norm2 (R.evalOrZero a q X) ^ 2 + 2 * (norm2 (R.evalOrZero a q X) * sc.e) + norm2 (R.evalOrZero a' q' X') ^ 2 +
      2 * (norm2 (R.evalOrZero a' q' X') * sc.e) + 2 * (sc.e * sc.e) := by rw [hRadiusBound8]; ring
  have h1 : norm2 (R.evalOrZero a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hNormLeT he.le
  have hNormMulLe : norm2 (R.evalOrZero a' q' X') * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hNormLeT2 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hRLeTwoT he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hELeHundredth he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  linarith only [key, hD, hSqExpand3, hRSq, h1, hNormMulLe, h2, h3, h4, h5, he]

theorem gram_partition_lower_bound {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ pairing2 (R.evalOrZero a q X) (partitionValue w.W Z) := by
  have hT := sc.hundred_le_T
  have hTCubedLeG := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hELeHundredth : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos4 (by norm_num)]; linarith)
  have hELeOne : sc.e ≤ 1 := by linarith
  obtain ⟨hCLogTNonneg, hIn, -⟩ := GatheredPointApproximation.normalized_model_identities ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_index_le_scale hCLogTNonneg
  have hxa := R.approx X ha hq hX
  have hFa := ZeroEstimates.Field.Quantitative2.pathApprox_partitionElement w hDataZ hOneLeT5 he hELeOne hH
  have hM := PartitionPrimeDistance.for_most_primes_dist_partition_le R hc ha hq hX hDataZ
  have hRatioNonneg16 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hScaleEstimate12 := ZeroEstimates.Field.Quantitative2.VanishingGram.parameter_ratio_lt_one (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hTCubedLeG he he1 sc.lambdaLe hRatioNonneg16 le_rfl
    hTPos4.le le_rfl (by linarith [w.card_slotIndex.le, w.card_index_le_scale]) hCLogTNonneg (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.gram_lower_of_close_reductions hxa hFa he hS1 hS2 hK0 sc.ω hIn hM hScaleEstimate12
  have hBoundD6 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have hDenomNe7 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNe7]]
    exact Real.sqrt_sq he.le
  have hNormSqEq : norm2 (partitionValue w.W Z) ^ 2 = H Z := normFromZero_partitionElement_sq hDataZ
  rw [hBoundD6, hNormSqEq] at key
  have hHNonneg : 0 ≤ H Z := by rw [← hNormSqEq]; positivity
  have hx0 : 0 ≤ norm2 (R.evalOrZero a q X) := normOf_nonneg _
  have hNormLeT : norm2 (R.evalOrZero a q X) ≤ sc.T := GatherAt.norm_gather_at_le_scale R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + H Z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hRadiusBound8 : r ^ 2 = (norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + H Z := Real.sq_sqrt (by positivity)
  have hRLeTwoT : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm2 (R.evalOrZero a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (r + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hSqExpand3 : (r + 14 * sc.e) ^ 2 = r ^ 2 + 28 * (r * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hRSq : r ^ 2 = norm2 (R.evalOrZero a q X) ^ 2 + 2 * (norm2 (R.evalOrZero a q X) * sc.e) + sc.e * sc.e + H Z := by
    rw [hRadiusBound8]; ring
  have h1 : norm2 (R.evalOrZero a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hNormLeT he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hRLeTwoT he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hELeHundredth he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right hOneLeT5 he.le
    linarith
  linarith only [key, hD, hSqExpand3, hRSq, h1, h2, h3, h4, h5, he]

theorem gram_signedDigit_lower_bound {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (topFiltration : SignedDigitExpansion) (hB : norm2 (topFiltration.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -totalWeightSum m a - sc.e * sc.T ^ 2 ≤ pairing2 (R.evalOrZero a q X) (topFiltration.neg2 w.W) := by
  have hT := sc.hundred_le_T
  have hTCubedLeG := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hELeHundredth : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos4 (by norm_num)]; linarith)
  have hELeOne : sc.e ≤ 1 := by linarith
  obtain ⟨hCLogTNonneg, hIn, -⟩ := GatheredPointApproximation.normalized_model_identities ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_index_le_scale hCLogTNonneg
  have hnn : norm2 (topFiltration.neg2 w.W) = norm2 (topFiltration.top w.W) := (norm_inner_dist_of_box_eq_zero (SignedDigitExpansion.of_equiv2 (W := w.W) topFiltration)).1
  have hNegNormNonneg : 0 ≤ norm2 (topFiltration.neg2 w.W) := normOf_nonneg _
  have hN : norm2 (topFiltration.neg2 w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := normOf_nonneg (topFiltration.top w.W)
    nlinarith
  have hxa := R.approx X ha hq hX
  have hFa := ZeroEstimates.Field.Quantitative2.pathApprox_signedDigit_neg w topFiltration hOneLeT5 he hELeOne hN
  have hM := SignedDigitPrimeDistance.for_most_primes_dist_neg_expansion_le R hc ha hq hX topFiltration
  have hRatioNonneg16 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hScaleEstimate12 := ZeroEstimates.Field.Quantitative2.VanishingGram.parameter_ratio_lt_one (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hTCubedLeG he he1 sc.lambdaLe hRatioNonneg16 le_rfl
    hTPos4.le le_rfl (by linarith [w.card_slotIndex.le, w.card_index_le_scale]) hCLogTNonneg (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.gram_lower_of_close_reductions hxa hFa he hS1 hS2 hK0 sc.ω hIn hM hScaleEstimate12
  have hBoundD6 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have hDenomNe7 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNe7]]
    exact Real.sqrt_sq he.le
  rw [hBoundD6] at key
  have hValueNonneg : 0 ≤ totalWeightSum m a := by
    unfold totalWeightSum totalWeight5
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hSNonempty : sc.ω.S.Nonempty := by
    obtain ⟨P, hP, -⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω hM (by norm_num)
    exact ⟨P, hP⟩
  have hCrossLe : totalWeightSum m a ≤ sc.T ^ 2 / 4 := SmallBallBound.profile_sum_le_quarter_scale_sq ha hSNonempty
  have hx0 : 0 ≤ norm2 (R.evalOrZero a q X) := normOf_nonneg _
  have hNormLeT : norm2 (R.evalOrZero a q X) ≤ sc.T := GatherAt.norm_gather_at_le_scale R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set s := √((norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + norm2 (topFiltration.neg2 w.W) ^ 2 + 2 * totalWeightSum m a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hSSqEq : s ^ 2 = (norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + norm2 (topFiltration.neg2 w.W) ^ 2 + 2 * totalWeightSum m a :=
    Real.sq_sqrt (by positivity)
  have hSLe : s ≤ 2 * sc.T := by
    rw [hs, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm2 (R.evalOrZero a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : norm2 (topFiltration.neg2 w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hNegNormNonneg hN 2
    nlinarith
  have hD : (sc.e + s + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (s + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hSqExpand3 : (s + 14 * sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hSSqExpand : s ^ 2 = norm2 (R.evalOrZero a q X) ^ 2 + 2 * (norm2 (R.evalOrZero a q X) * sc.e) + sc.e * sc.e +
      norm2 (topFiltration.neg2 w.W) ^ 2 + 2 * totalWeightSum m a := by rw [hSSqEq]; ring
  have h1 : norm2 (R.evalOrZero a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hNormLeT he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hSLe he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hELeHundredth he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right hOneLeT5 he.le
    linarith
  linarith only [key, hD, hSqExpand3, hSSqExpand, h1, h2, h3, h4, h5, he]

end ZetaTheory.RealizationSystem.GatheredGramLowerBounds
