/- Reading edition
Proves measurability of upper and lower threshold profiles and preserves shift chains when
they replace a profile. Gives explicit polynomial inequalities among S, G, λ, and related
parameters such as bounds by S³⁰ and G³.
-/

module
public import P.AuxiliaryBounds.I.IntegerShearBranchingData
public import P.AuxiliaryBounds.R.RationalShiftApproxOverRationals
public import P.AuxiliaryBounds.I.IntegerSL2FiberInterpolationBound
public import P.AuxiliaryBounds.R.RationalPointApproximationQuality
public import P.AuxiliaryBounds.I.IntegerStepRescaling
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ThresholdParameterBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private lemma iterate_le_S {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    ThresholdIteration.shiftedProfile2 g om i ≤ S := by
  unfold ThresholdIteration.shiftedProfile2
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_upperThreshold {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hGammaMeasurable2 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (upperThreshold2 γ e om i) := by
  unfold upperThreshold2 ThresholdIteration.upperThreshold2 ThresholdIteration.shiftedProfile2
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (hGammaMeasurable2.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_lowerThreshold {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (lowerThreshold2 e om i) := by
  unfold lowerThreshold2 ThresholdIteration.lowerThreshold2
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem shiftChain_thresholds {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {V : Fin 2 → SampleDomain → ℤ} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : IsDecreasingProfile i₀ om) (hOmLe : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : ShiftChainCondition ω S n (fun _ => ![om, om]) V) :
    ShiftChainCondition ω S n (fun _ => ![upperThreshold2 γ e om, lowerThreshold2 e om]) V := by
  obtain ⟨hmeas, -, hanti, hOmBound⟩ := hom
  have hS1 : 1 ≤ S := by have := hOmLe 0 0; have := (om 0 0).2; linarith
  have hGammaLeS : ∀ i μ, (upperThreshold2 γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold upperThreshold2 ThresholdIteration.upperThreshold2
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := iterate_le_S (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => hOmLe j μ) i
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
    refine ⟨measurable_upperThreshold hGammaMeasurable2 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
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
    refine ⟨measurable_lowerThreshold hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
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



theorem bandIndicator_eq_indicator {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hLogGLe : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaLe3 : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have hSigmaPos : 0 < σ := by linarith
  have hGPos13 : 0 < G := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul hSigmaPos.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hls : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos hSigmaPos
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h1 : 1 + Real.log (σ * G ^ 2) ≤ 1 + 3 * S := by rw [hl]; linarith
  have h2 : 0 ≤ 1 + Real.log (σ * G ^ 2) := by rw [hl]; linarith
  have h3 : 40 * σ * (1 + Real.log (σ * G ^ 2)) ≤ 40 * S * (1 + 3 * S) :=
    mul_le_mul (by linarith) h1 h2 (by linarith)
  nlinarith

theorem parameter_sum_le_pow30 {S G σ lam ρ₀ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hLogGLe : Real.log G ≤ S) (hσ : 1 ≤ σ)
    (hSigmaLe3 : σ ≤ S) (hLamLowerBound : 1 ≤ lam) (hLamLe3 : lam ≤ G) (hRhoGe2 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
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
  have hOneLeSCube : 1 ≤ S ^ 3 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t2 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) hLogGLe hLogGNonneg (by positivity)
  have hLogProductBound : 80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 80 * (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul (by linarith) hL' hLogNonneg (by positivity)
  have hPowFourLe2 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hSLeSFifth : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hMillionLeS25 : (10 ^ 6 : ℝ) ≤ S ^ 25 := by
    calc (10 ^ 6 : ℝ) ≤ 100 ^ 25 := by norm_num
      _ ≤ S ^ 25 := pow_le_pow_left₀ (by norm_num) hS 25
  have hS30Factor : S ^ 30 = S ^ 5 * S ^ 25 := by ring
  have h5 : 0 ≤ S ^ 5 := by positivity
  have key : 10 ^ 6 * S ^ 5 ≤ S ^ 30 := by
    rw [hS30Factor, mul_comm (10 ^ 6 : ℝ)]
    exact mul_le_mul_of_nonneg_left hMillionLeS25 h5
  have e2 : 4 * 10 ^ 4 * (4 * S ^ 3) * S = 160000 * S ^ 4 := by ring
  have hExpEqPow2 : 80 * (17 * S ^ 3) * (202 * S ^ 2) = 274720 * S ^ 5 := by ring
  nlinarith



private lemma power_ladder_bounds {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hS0 : 0 ≤ S := by linarith
  have e2 : S ^ 2 = S * S := by ring
  have hExpEqPow2 : S ^ 3 = S * S ^ 2 := by ring
  have hS4Factor : S ^ 4 = S * S ^ 3 := by ring
  have hS10Factor : S ^ 10 = S ^ 5 * S ^ 5 := by ring
  have hHundredPowFiveLeS5 : (100 : ℝ) ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_le_mul_of_nonneg_right hS hS0
  · rw [hExpEqPow2]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [hS4Factor]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [hS10Factor]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem parameter_bounds_cube {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (hGLarge3 : S ^ 50 ≤ G)
    (hLogGLe : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaLe3 : σ ≤ S) (hOneLeHn4 : Real.log Hn ≤ S) (hk : 0 ≤ k) (hkLeG : k ≤ G)
    (ht₀ : 1 ≤ t₀) (hkMulTZeroEqLam : k * t₀ = lam) (hLamLe3 : lam ≤ G) (hRhoGe : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, hPTwoSpec, hPTwoAux, hPTwoBound⟩ := power_ladder_bounds hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hS10LeG : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hGLarge3
  have hS4LeS10 : S ^ 4 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have hOneLeG : (1 : ℝ) ≤ G := by linarith
  have hGPos13 : (0 : ℝ) < G := by linarith
  have hGLeGCube : G ≤ G ^ 3 := le_self_pow₀ hOneLeG (by norm_num)
  have hHundredGLeGSq : 100 * G ≤ G ^ 2 := by
    have e : G ^ 2 = G * G := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hGPos13.le
  have hGCubeFactor : G ^ 3 = G * G ^ 2 := by ring
  have hLogGNonneg2 : 0 ≤ Real.log G := Real.log_nonneg hOneLeG
  have hX : S ^ 3 + ρ₀ + 3 ≤ S ^ 4 := by linarith
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  · have h1 : k * (t₀ * (S ^ 3 + ρ₀) + 3) = lam * (S ^ 3 + ρ₀) + 3 * k := by rw [← hkMulTZeroEqLam]; ring
    rw [h1, hGCubeFactor]
    have h2 : lam * (S ^ 3 + ρ₀) ≤ G * (S ^ 3 + ρ₀) :=
      mul_le_mul_of_nonneg_right hLamLe3 (by positivity)
    have h3 : G * (S ^ 3 + ρ₀ + 3) ≤ G * G ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hGPos13.le
    have h4 : G * (S ^ 3 + ρ₀ + 3) = G * (S ^ 3 + ρ₀) + 3 * G := by ring
    linarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      mul_le_mul (by linarith) hLogGLe hLogGNonneg2 (by positivity)
    have hScaledS4MulS : 4 * 10 ^ 4 * S ^ 4 * S = 4 * 10 ^ 4 * S ^ 5 := by ring
    have hB' : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by
      linarith
    have hTotalNonneg : 0 ≤ B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G := by positivity
    rw [hGCubeFactor]
    exact mul_le_mul hLamLe3 hB' hTotalNonneg hGPos13.le



theorem small_parameter_bounds2 {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (hGLarge3 : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (htZeroLeLam : t₀ ≤ lam) (hk : 0 ≤ k) (hkLeG : k ≤ G) (hFourLeRhoZero2 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with hxEqInvS
  have hx0 : 0 < x := inv_pos.mpr hS0
  have hx : x ≤ 1 / 100 := by
    rw [hxEqInvS, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hS
  have hSMulXEqOne : S * x = 1 := by rw [hxEqInvS]; field_simp
  have hS50Pos : 0 < S ^ 50 := by positivity
  have hGPos13 : 0 < G := lt_of_lt_of_le hS50Pos hGLarge3
  have hInvGLeX50 : G⁻¹ ≤ x ^ 50 := by
    rw [hxEqInvS, inv_pow]
    exact inv_anti₀ hS50Pos hGLarge3
  have hInvGNonneg : 0 ≤ G⁻¹ := inv_nonneg.mpr hGPos13.le
  have hPowFourLe2 : 0 < S ^ 4 := by positivity
  have hTZeroPos : 0 < t₀ := lt_of_lt_of_le hPowFourLe2 ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [hxEqInvS, inv_pow]
    exact inv_anti₀ hPowFourLe2 ht₀
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ hTZeroPos htZeroLeLam).trans hti
  have hInvLamNonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr (hTZeroPos.trans_le htZeroLeLam).le
  have hPolynomialLeS7 : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h3 : S ^ 3 * 100 ≤ S ^ 3 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hSixLeSSq : (6 : ℝ) ≤ S ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h2 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) ≤ S ^ 7 := by linarith
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : S ^ 7 * x ^ 8 = x := by
      have : S ^ 7 * x ^ 8 = (S * x) ^ 7 * x := by ring
      rw [this, hSMulXEqOne]; ring
    rw [one_div]
    linarith
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have hKMulInvGLeOne : k * G⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hGPos13]; exact hkLeG
      have h5 : (k * G⁻¹) * G⁻¹ ≤ 1 * G⁻¹ := mul_le_mul_of_nonneg_right hKMulInvGLeOne hInvGNonneg
      calc 2 * k * G⁻¹ ^ 2 = 2 * ((k * G⁻¹) * G⁻¹) := by ring
        _ ≤ 2 * (1 * G⁻¹) := by linarith
        _ = 2 * G⁻¹ := by ring
    have h2 : 2 * G⁻¹ ≤ 2 * x ^ 50 := by linarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have hX9Pos : 0 < x ^ 9 := by positivity
      have hX40LeOne : x ^ 40 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have hX41LeX : x ^ 41 ≤ x := by
        calc x ^ 41 = x * x ^ 40 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left hX40LeOne hx0.le
          _ = x := by ring
      have hs : 2 * x ^ 41 + x ≤ 1 := by linarith
      calc 2 * x ^ 50 + x ^ 10 = x ^ 9 * (2 * x ^ 41 + x) := by ring
        _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left hs hX9Pos.le
        _ = x ^ 9 := by ring
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      have : G⁻¹ ^ 2 ≤ (x ^ 50) ^ 2 := pow_le_pow_left₀ hInvGNonneg hInvGLeX50 2
      rw [← pow_mul] at this
      linarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      rw [div_eq_mul_inv]; linarith
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := mul_le_mul_of_nonneg_right hli (by positivity)
      calc lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := this
        _ = x ^ 14 := by ring
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · nlinarith


end ZeroEstimates.ThresholdParameterBounds
