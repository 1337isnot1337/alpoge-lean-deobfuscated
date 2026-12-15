/- Reading edition
Shows that upper and lower threshold profiles preserve the shift chain condition and
bounds associated logarithmic expressions by powers of the scale parameters.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.T.ThresholdParameterBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ThresholdShiftChain
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

private lemma weight_update_le {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    ThresholdIteration.shiftedProfile2 g om i ≤ S := by
  unfold ThresholdIteration.shiftedProfile2
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_weight_transform {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hGammaMeasurable2 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (upperThreshold2 γ e om i) := by
  unfold upperThreshold2 ThresholdIteration.upperThreshold2 ThresholdIteration.shiftedProfile2
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (hGammaMeasurable2.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_weight_update {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (lowerThreshold2 e om i) := by
  unfold lowerThreshold2 ThresholdIteration.lowerThreshold2
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem shiftChain_thresholds {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {ω : PrimeWeights2} {S : ℝ}
    {n : ℕ} {V : Fin 2 → SampleDomain → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : IsDecreasingProfile i₀ om) (hOmLe : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : w.ShiftChainCondition ω S n (fun _ => ![om, om]) V) :
    w.ShiftChainCondition ω S n (fun _ => ![upperThreshold2 γ e om, lowerThreshold2 e om]) V := by
  obtain ⟨hmeas, -, hanti, hOmBound⟩ := hom
  have hS1 : 1 ≤ S := by have := hOmLe 0 0; have := (om 0 0).2; linarith
  have hGammaLeS : ∀ i μ, (upperThreshold2 γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold upperThreshold2 ThresholdIteration.upperThreshold2
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := weight_update_le (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => hOmLe j μ) i
    have h2 := hOmLe i μ
    linarith
  have hLeS2 : ∀ i μ, (lowerThreshold2 e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold lowerThreshold2 ThresholdIteration.lowerThreshold2
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := hOmLe i μ
    have h2 := hOmLe (i + 1) μ
    linarith
  have hX : IsDecreasingProfile n (upperThreshold2 γ e om) := by
    refine ⟨measurable_weight_transform hGammaMeasurable2 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact hGammaLeS m μ
    · unfold upperThreshold2 ThresholdIteration.upperThreshold2
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : ThresholdIteration.shiftedProfile2 (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [ThresholdIteration.shiftedProfile2]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ ThresholdIteration.shiftedProfile2 (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold ThresholdIteration.shiftedProfile2
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have hTermM := hOmBound m (by omega)
      have topGram := hOmBound (m - 1) (by omega)
      simp [upperThreshold2, ThresholdIteration.upperThreshold2, ThresholdIteration.shiftedProfile2, hm0, hTermM, topGram, he₀]
  have hY : IsDecreasingProfile n (lowerThreshold2 e om) := by
    refine ⟨measurable_weight_update hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact hLeS2 m μ
    · unfold lowerThreshold2 ThresholdIteration.lowerThreshold2
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have hTermM := hOmBound m (by omega)
      have topGram := hOmBound (m + 1) (by omega)
      simp [lowerThreshold2, ThresholdIteration.lowerThreshold2, hTermM, topGram, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P hP2 => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P hP2
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact hGammaLeS m μ
    · exact hLeS2 m μ

theorem parameter_sum_le_pow30 {S G σ lam ρ₀ c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hCLeS2 : c ≤ S) (hG : 1 ≤ G)
    (hLogGLe : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaLe3 : σ ≤ S) (hLamLowerBound : 1 ≤ lam) (hLamLe3 : lam ≤ G) (hRhoGe2 : 4 ≤ ρ₀)
    (hρ : ρ₀ ≤ 200 * S ^ 2) :
    2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hLogNonneg : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) hLamLe3
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t1 : 2 * (σ + 1) ≤ 2 * S + 2 := by linarith
  have t2 : 40 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) hLogGLe hLogGNonneg (by positivity)
  have hProdLe : (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul hC hL' hLogNonneg (by positivity)
  have hPowFourLe2 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hSLePow3 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e2 : 40 * (4 * S ^ 3) * S = 160 * S ^ 4 := by ring
  have hExpEqPow2 : (17 * S ^ 3) * (202 * S ^ 2) = 3434 * S ^ 5 := by ring
  have hSumNonneg : 0 ≤ 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
    have : 0 ≤ 40 * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) hLogGNonneg
    have : 0 ≤ (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := mul_nonneg (by positivity) hLogNonneg
    linarith
  have hX : 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 4000 * S ^ 5 := by nlinarith
  have hFourThousandLe : (4000 : ℝ) ≤ S ^ 24 := by
    calc (4000 : ℝ) ≤ 100 ^ 24 := by norm_num
      _ ≤ S ^ 24 := pow_le_pow_left₀ (by norm_num) hS 24
  have key : S * (4000 * S ^ 5) ≤ S ^ 30 := by
    have e : S ^ 30 = S ^ 6 * S ^ 24 := by ring
    have e' : S * (4000 * S ^ 5) = S ^ 6 * 4000 := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hFourThousandLe (by positivity)
  have e : 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) = c * (2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀)) := by ring
  rw [e]
  calc _ ≤ S * (4000 * S ^ 5) := mul_le_mul hCLeS2 hX hSumNonneg hS0.le
    _ ≤ S ^ 30 := key

theorem scaled_log_sum_le_cube {S G σ lam ρ₀ B c : ℝ} (hS : 100 ≤ S) (hGLarge3 : S ^ 50 ≤ G) (hLogGLe : Real.log G ≤ S)
    (hσ : 1 ≤ σ) (hSigmaLe3 : σ ≤ S) (hc0 : 0 ≤ c) (hCLeS2 : c ≤ S) (hLamNonneg : 0 ≤ lam) (hLamLe3 : lam ≤ G)
    (hRhoGe : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B) (hB : B ≤ G) :
    lam * (B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hHundredSLe : 100 * S ≤ S ^ 2 := by nlinarith
  have hS10LeG : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hGLarge3
  have hTwoHundredLe : 200 * S ^ 5 ≤ S ^ 10 := by
    have e : S ^ 10 = S ^ 5 * S ^ 5 := by ring
    have h5 : (200 : ℝ) ≤ S ^ 5 := by
      calc (200 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have hOneLeG : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) hGLarge3
  have hHundredLeG : (100 : ℝ) ≤ G := le_trans (le_trans hS (le_self_pow₀ hS1 (by norm_num))) hGLarge3
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hOneLeG
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have t1 : 2 * c * (σ + 1) ≤ 2 * S * (S + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have t2 : 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * S * (4 * S ^ 3) * S :=
    mul_le_mul (mul_le_mul (by linarith) hA (by positivity) (by positivity)) hLogGLe hLogGNonneg (by positivity)
  have hPowFourLe2 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSqLeFifth : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSLePow3 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have e2 : 2 * S * (S + 1) = 2 * S ^ 2 + 2 * S := by ring
  have hExpEqPow2 : 40 * S * (4 * S ^ 3) * S = 160 * S ^ 5 := by ring
  have hB' : B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by nlinarith
  have hBNonneg : 0 ≤ B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := by
    have : 0 ≤ 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) hLogGNonneg
    have : 0 ≤ 2 * c * (σ + 1) := by positivity
    linarith
  have e : G ^ 3 = G * G ^ 2 := by ring
  rw [e]
  exact mul_le_mul hLamLe3 hB' hBNonneg (by linarith)

end ZeroEstimates.Field.Quantitative2.ThresholdShiftChain
