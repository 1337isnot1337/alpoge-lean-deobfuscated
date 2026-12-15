/- Reading edition
Integrates pointwise excess estimates for constant profile families over the admissible
window to lower bound a scaled mass by the lower cone mass plus an inner product and a
defect correction.
-/

module

public import P.AuxiliaryBounds.P.ProjectiveFiltrationPairingBound
public import P.AuxiliaryBounds.W.WindowedLogInnerProduct

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ShearInterpolation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a c : ℕ → ℝ → ℝ≥0}

omit [Fact (Nat.Prime p)] in
private theorem excess_le_card_mul_diff (hk : 1 ≤ N.card) (m : ℕ) (μ : ℝ) :
    (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ - c m μ : ℝ≥0) : ℝ) := by
  unfold positiveWeightExcess
  simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
  set D : ℝ := ((a m μ - c m μ : ℝ≥0) : ℝ) with hD
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have hCardNNonneg : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMinExprLeCardMulD : N.card * (2 * min D μ - D) - 2 * μ ≤ N.card * D := by
    rcases le_or_gt 0 μ with h | h
    · have : 2 * min D μ - D ≤ D := by have := min_le_left D μ; linarith
      nlinarith
    · have hm : min D μ = μ := min_eq_right (by linarith)
      rw [hm]
      have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      nlinarith
  rcases le_total 0 (N.card * (2 * min D μ - D) - 2 * μ) with h | h
  · rw [Real.coe_toNNReal _ h]; exact hMinExprLeCardMulD
  · rw [Real.toNNReal_of_nonpos h]; simp only [NNReal.coe_zero]; positivity

omit [Fact (Nat.Prime p)] in
private theorem pointwise_diff_bound (hk : 3 ≤ N.card) {scale12 lo hi : ℝ} (m : ℕ) (μ : ℝ) (hLowerBound17 : (a m μ : ℝ) ≤ scale12)
    (hca : c m μ ≤ a m μ)
    (hEval13 : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) :
    N.card * lo * (a m μ : ℝ) - scale12 ^ 2 ≤
      lo * ((((∑ _v ∈ N, (a m μ + c m μ)) - positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ) / 2 : ℝ≥0) : ℝ) +
        (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) * ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) := by
  have hOneLe29 : 1 ≤ N.card := by omega
  have hCardBound15 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hCCastLeA : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca
  have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
  have hsum : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) = N.card * ((a m μ : ℝ) + c m μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hd : (a m μ : ℝ) - c m μ = 0
  · have hac : a m μ = c m μ := by
      have : (a m μ : ℝ) = c m μ := by linarith
      exact_mod_cast this
    have hG : positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ = 0 := by
      have h := excess_le_card_mul_diff (N := N) (a := a) (c := c) hOneLe29 m μ
      rw [hac, tsub_self, NNReal.coe_zero, mul_zero] at h
      exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)
    rw [hG, tsub_zero, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_div, hsum, hac]
    have hB : 0 ≤ scale12 ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  · obtain ⟨⟨hMuPos, hMuDivPos⟩, hMuDivLeD, hDistLe⟩ := hEval13 hd
    have hμ0 : 0 < μ := lt_of_lt_of_le hlo hMuPos
    set D : ℝ := (a m μ : ℝ) - c m μ with hD
    have hCastSubEqD : ((a m μ - c m μ : ℝ≥0) : ℝ) = D := NNReal.coe_sub hca
    have hTwoMuLeCardMulD : 2 * μ ≤ N.card * D := by
      have hCardNPos : (0 : ℝ) < N.card := by linarith
      rw [div_le_iff₀ hCardNPos] at hMuDivLeD
      linarith
    have hG : (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) = N.card * D - 2 * μ := by
      unfold positiveWeightExcess
      simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
      rw [hCastSubEqD, min_eq_left hDistLe]
      rw [Real.coe_toNNReal _ (by nlinarith)]
      ring
    have hDiffLeSum : positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ ≤ ∑ _v ∈ N, (a m μ + c m μ) := by
      rw [← NNReal.coe_le_coe, hG, hsum]
      nlinarith
    have hCastMinEqLo : ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) = lo := by
      rw [min_eq_left (Real.toNNReal_le_toNNReal hMuPos), Real.coe_toNNReal _ hlo.le]
    rw [hCastMinEqLo, NNReal.coe_div, NNReal.coe_sub hDiffLeSum, hG, hsum]
    norm_num
    have hLoMulMuLeSq : lo * μ ≤ scale12 ^ 2 := by nlinarith
    nlinarith

private theorem measurableSet_admissibleWindow4 : MeasurableSet (admissibleInterval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (supportedWeight_intervalIndicator (p := p)).1.1

private theorem integrable_cut_out {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ} (hfb : ∀ μ, (f μ : ℝ) ≤ B) :
    Integrable (fun μ => (ZeroEstimates.cut2 p f μ : ℝ)) (logMeasure p) := by
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hm : Measurable fun μ => (ZeroEstimates.cut2 p f μ : ℝ) := (hf.indicator measurableSet_admissibleWindow4).coe_nnreal_real
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ ZeroEstimates.cut2 p f μ := NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact hfb μ
  · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero]
    exact (NNReal.coe_nonneg _).trans (hfb μ)

private theorem integrable_mul_cut {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hfb : ∀ μ, (f μ : ℝ) ≤ B) (hgb : ∀ μ, (g μ : ℝ) ≤ C) :
    Integrable (fun μ => (ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ) (logMeasure p) := by
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hm : Measurable fun μ => (ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ :=
    ((hf.indicator measurableSet_admissibleWindow4).coe_nnreal_real).mul ((hg.indicator measurableSet_admissibleWindow4).coe_nnreal_real)
  have hB : 0 ≤ B := (NNReal.coe_nonneg _).trans (hfb 0)
  have hC : 0 ≤ C := (NNReal.coe_nonneg _).trans (hgb 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (B * C) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (ZeroEstimates.cut2 p f μ : ℝ) ≤ B := by
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact hfb μ
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, hB]
  have h2 : (ZeroEstimates.cut2 p g μ : ℝ) ≤ C := by
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact hgb μ
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, hC]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) hB

omit [Fact (Nat.Prime p)] in
private theorem measurable_diff (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable (positiveWeightExcess N ((fun _ => a) - fun _ => c) m) := by
  unfold positiveWeightExcess
  simp only [Pi.sub_apply]
  have hd : Measurable fun μ => ((a m μ - c m μ : ℝ≥0) : ℝ) := ((ha m).sub (hc m)).coe_nnreal_real
  fun_prop

omit [Fact (Nat.Prime p)] in
private theorem measurable_lower_half (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable fun μ => ((∑ _v ∈ N, (a m μ + c m μ)) - positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ) / 2 := by
  have hg := measurable_diff (N := N) ha hc m
  have hs : Measurable fun μ => ∑ _v ∈ N, (a m μ + c m μ) :=
    Finset.measurable_sum N fun _ _ => (ha m).add (hc m)
  exact (hs.sub hg).div_const _

private theorem logInner_diff_bound (hAMeas : ∀ m, Measurable (a m)) (hCMeas : ∀ m, Measurable (c m)) (hk : 3 ≤ N.card)
    {scale12 lo hi : ℝ} (hLowerBound17 : ∀ m μ, (a m μ : ℝ) ≤ scale12) (hca : ∀ m μ, c m μ ≤ a m μ)
    (hEval13 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (m : ℕ) :
    N.card * lo * weightMass p (ZeroEstimates.cut2 p (a m)) - scale12 ^ 2 * Real.log p ≤
      lo * weightMass p (ZeroEstimates.cut2 p (lowerProjectiveProfile N (fun _ => a) (fun _ => c) m)) +
        weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) (ZeroEstimates.cut2 p fun μ => min lo.toNNReal μ.toNNReal) := by
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hOneLe29 : 1 ≤ N.card := by omega
  have hCardBound15 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hScaleNonneg8 : 0 ≤ scale12 := (NNReal.coe_nonneg _).trans (hLowerBound17 0 0)
  have hG : ∀ μ, (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * scale12 := fun μ => by
    refine (excess_le_card_mul_diff hOneLe29 m μ).trans (mul_le_mul_of_nonneg_left ?_ hCardBound15)
    rw [NNReal.coe_sub (hca m μ)]
    have := NNReal.coe_nonneg (c m μ)
    linarith [hLowerBound17 m μ]
  have hS : ∀ μ, (lowerProjectiveProfile N (fun _ => a) (fun _ => c) m μ : ℝ) ≤ N.card * (2 * scale12) := fun μ => by
    unfold lowerProjectiveProfile
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      rw [NNReal.coe_div]
      have h1 : ((∑ _v ∈ N, (a m μ + c m μ)) - positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) ≤
          ∑ _v ∈ N, (a m μ + c m μ) := tsub_le_self
      have h2 : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) ≤ N.card * (2 * scale12) := by
        simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
        have := hLowerBound17 m μ
        have : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca m μ
        nlinarith
      have h3 : (((∑ _v ∈ N, (a m μ + c m μ)) - positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) : ℝ) ≤
          N.card * (2 * scale12) := (NNReal.coe_le_coe.2 h1).trans h2
      have h4 := NNReal.coe_nonneg ((∑ _v ∈ N, (a m μ + c m μ)) - positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ)
      rw [NNReal.coe_ofNat]
      linarith
    · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero]; positivity
  have hM : ∀ μ : ℝ, ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) ≤ lo := fun μ => by
    have := NNReal.coe_le_coe.2 (min_le_left lo.toNNReal μ.toNNReal)
    rwa [Real.coe_toNNReal _ hlo.le] at this
  have hMeasurableDiff : Measurable (lowerProjectiveProfile N (fun _ => a) (fun _ => c) m) :=
    (measurable_lower_half (N := N) hAMeas hCMeas m).indicator measurableSet_admissibleWindow4
  have hmM : Measurable fun μ : ℝ => min lo.toNNReal μ.toNNReal := by fun_prop
  have hCoordPosPartIntegrable := integrable_cut_out (p := p) (hAMeas m) (hLowerBound17 m)
  have hSumPosPartIntegrable := integrable_cut_out (p := p) hMeasurableDiff hS
  have hIntegralEstimate := integrable_mul_cut (p := p) (measurable_diff (N := N) hAMeas hCMeas m) hmM hG hM
  have hconst : ∫ _μ, scale12 ^ 2 ∂logMeasure p = scale12 ^ 2 * Real.log p := by
    simp only [integral_const, smul_eq_mul, ZeroEstimates.WeightSum.logMeasure_real_univ]
    ring
  unfold weightMass weightInner
  calc N.card * lo * ∫ μ, (ZeroEstimates.cut2 p (a m) μ : ℝ) ∂logMeasure p - scale12 ^ 2 * Real.log p
      = ∫ μ, (N.card * lo * (ZeroEstimates.cut2 p (a m) μ : ℝ) - scale12 ^ 2) ∂logMeasure p := by
        rw [integral_sub (hCoordPosPartIntegrable.const_mul _) (integrable_const _), integral_const_mul, hconst]
    _ ≤ ∫ μ, (lo * (ZeroEstimates.cut2 p (lowerProjectiveProfile N (fun _ => a) (fun _ => c) m) μ : ℝ) +
          (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
            ZeroEstimates.cut2 p (fun μ => min lo.toNNReal μ.toNNReal) μ) ∂logMeasure p := by
        refine integral_mono ((hCoordPosPartIntegrable.const_mul _).sub (integrable_const _)) ((hSumPosPartIntegrable.const_mul _).add hIntegralEstimate) fun μ => ?_
        by_cases hμ : μ ∈ admissibleInterval p
        · simp only [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
          exact pointwise_diff_bound hk m μ (hLowerBound17 m μ) (hca m μ) (hEval13 m μ) hlo hlh hhi
        · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero, mul_zero, add_zero]
          nlinarith [sq_nonneg scale12]
    _ = _ := by rw [integral_add (hSumPosPartIntegrable.const_mul _) hIntegralEstimate, integral_const_mul]

private theorem logIntegral_le_mul_log {f : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    weightMass p (ZeroEstimates.cut2 p f) ≤ B * Real.log p := by
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hc : ∫ _μ, B ∂logMeasure p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, ZeroEstimates.WeightSum.logMeasure_real_univ]
    ring
  unfold weightMass
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact hf μ
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, hB]

theorem mass_lower_bound_combined {n : ℕ} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {T scale12 lo hi : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hLowerBound17 : ∀ m μ, (a m μ : ℝ) ≤ scale12)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) :
    N.card * lo * mass2 p n a - 10 * scale12 ^ 2 * T ≤
      (lo.toNNReal : ℝ) * mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m))
          (ZeroEstimates.cut2 p fun μ => min lo.toNNReal μ.toNNReal) -
        3 * (lo.toNNReal : ℝ) * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hOneLe29 : 1 ≤ N.card := by omega
  have hCardBound15 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hScaleNonneg8 : 0 ≤ scale12 := (NNReal.coe_nonneg _).trans (hLowerBound17 0 0)
  have hLogPNonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Real.coe_toNNReal _ hlo.le]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) =>
    logInner_diff_bound (N := N) (p := p) ha.1 hc.1 hk hLowerBound17 hca hEval13 hlo hlh hhi m
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hValueEqSum : mass2 p n a = ∑ i ∈ Finset.range n, weightMass p (ZeroEstimates.cut2 p (a i)) := rfl
  have hDiffValueEqSum : mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) =
      ∑ i ∈ Finset.range n, weightMass p (ZeroEstimates.cut2 p (lowerProjectiveProfile N (fun _ => a) (fun _ => c) i)) := rfl
  have hScaledLogLeSqMulT : (n : ℝ) * (scale12 ^ 2 * Real.log p) ≤ scale12 ^ 2 * T := by nlinarith [sq_nonneg scale12]
  have hTotalLeCardMulT : totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) ≤ N.card * scale12 * T := by
    unfold totalDefectLogIntegral
    calc ∑ m ∈ Finset.range n, weightMass p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m))
        ≤ ∑ _m ∈ Finset.range n, N.card * scale12 * Real.log p := Finset.sum_le_sum fun m _ =>
          logIntegral_le_mul_log (by positivity) fun μ => (excess_le_card_mul_diff hOneLe29 m μ).trans (by
            rw [NNReal.coe_sub (hca m μ)]
            have := NNReal.coe_nonneg (c m μ)
            nlinarith [hLowerBound17 m μ])
      _ = N.card * scale12 * (n * Real.log p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ N.card * scale12 * T := by gcongr
  have hL2 : 3 * lo * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) / (N.card - 2) ≤ 9 * scale12 ^ 2 * T := by
    have hCardSubTwoPos : (0 : ℝ) < N.card - 2 := by linarith
    rw [div_le_iff₀ hCardSubTwoPos]
    have h1 : 3 * lo * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) ≤ 3 * lo * (N.card * scale12 * T) := by
      gcongr
    have h2 : lo * N.card ≤ 3 * scale12 * (N.card - 2) := by nlinarith
    have hMulTNonneg : 0 ≤ scale12 * T := by positivity
    nlinarith
  have hC : ∑ x ∈ Finset.range n, lo * weightMass p (ZeroEstimates.cut2 p (lowerProjectiveProfile N (fun _ => a) (fun _ => c) x)) =
      lo * mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) := by rw [hDiffValueEqSum, Finset.mul_sum]
  rw [hC, ← hValueEqSum] at hsum
  linarith

end ZeroEstimates.ShearInterpolation
