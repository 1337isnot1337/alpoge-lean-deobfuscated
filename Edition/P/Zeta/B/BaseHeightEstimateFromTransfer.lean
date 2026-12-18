/- Reading edition
Combines band approximant existence and a quantitative transfer bound to produce
uniform approximation parameters and block approximation data under scale constraints.
No base height estimate is stated. The names logTwoSteps and hWitness29 are archive
names. Their roles come from the hypotheses they sit in, not from the names.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BaseParameterMonotonicity
public import P.Zeta.M.MainApproximationTransport
public import P.Zeta.D.DimensionReductionSetup
public import P.Zeta.D.DisjointCopyReplication
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.DefectVanishesOn

open Classical

theorem exists_uniform_approximation_parameters (hH : ZeroEstimates.BandApproximantExists) (hT : BlockIndex3.MainApproximation) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ epsilon3 : ℝ, 0 < epsilon3 ∧ ∀ xValue : ℝ,
    ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C₁ K c : ℕ, ∀ B : ℝ, ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ U : ℝ) (n κ kl logTwoSteps intermediateBound R W N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → WideScaleApproximationBounds ce C₁ c B x sc h η ε Θ n κ kl logTwoSteps intermediateBound R → ε = (n : ℝ) ^ (-epsilon3) →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n → η ≤ x ^ (-h₀) → x ≤ Θ →
      (R : ℝ) ≤ twoFifths h * Θ ^ (C₁ + 1) → Real.log intermediateBound ≤ xValue * n * Real.log n →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ intermediateBound →
      (intermediateBound : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
    Nonempty (BlockApproximationData w sc h η β n (Fin κ × Fin N) q q₁
        (indexedBandWeight η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (BlockSlotIndex κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (BlockSlotIndex κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (BlockSlotIndex κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨ceThreshold, hO⟩ := DimensionReduction2.main_approximation_bound hH hT
  refine ⟨ceThreshold, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨C, hC, hO⟩ := hO ce hce
  refine ⟨2 * C₀ + 8, by positivity, fun xValue => ?_⟩
  obtain ⟨C', hC', hM⟩ := DimensionReduction2.dimension_scaled_bound_exists C₀ C xValue hC₀ hC
  refine ⟨C', hC', fun ϑ A hA => ?_⟩
  obtain ⟨C₁, K, c₁, hO⟩ := hO (max A 0)
  obtain ⟨c₀, hM⟩ := hM ϑ A hA K
  refine ⟨1, one_pos, C₁, K, max c₁ c₀, fun B => ?_⟩
  obtain ⟨x₁, hM⟩ := hM ce B
  refine ⟨max x₁ 10000, fun x w sc h η ε Θ U n κ kl logTwoSteps intermediateBound R W N q q₁ _ _ hx hS hε hn₁ hn₂ hn₃ hn₄ hη hTheta hR
    hLogFormLe hq₁ hq hWitness29 hWBound2 hY hU₁ hU₂ hN₁ hK₁ hK₂ => ?_⟩
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hTenThousandLeX : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hε0 : 0 < ε := hS.ε_pos
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hS.scale9.hPowLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hS₁ : WideScaleApproximationBounds ce C₁ c₁ B x sc h η ε Θ n κ kl logTwoSteps intermediateBound R := hS.mono hx0 le_rfl (le_max_left _ _)
  have hScaleMono : WideScaleApproximationBounds ce C₁ c₀ B x sc h η ε Θ n κ kl logTwoSteps intermediateBound R := hS.mono hx0 le_rfl (le_max_right _ _)
  have hEtaLeInvTenThousand : η ≤ 1 / 10000 := by
    rw [Real.rpow_neg_one] at hη
    calc η ≤ x⁻¹ := hη
      _ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hTenThousandLeX
  have hEpsPowerLeQOne : ((C₁ : ℝ) / ε) ^ n * sc.T ^ c₁ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (le_max_left _ _)) (by positivity)) hq₁
  have hWeightedPowerBound : (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c₁ ≤ intermediateBound :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (le_max_left _ _)) (by positivity)) hWBound2
  have hY' : (intermediateBound : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₁ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeHT (le_max_left _ _)) (by positivity)) hY
  obtain ⟨I⟩ := hO B x w sc h η ε Θ U β n κ kl logTwoSteps intermediateBound R W q q₁ hS₁ hx0 hβ hβ' hEtaLeInvTenThousand hR hEpsPowerLeQOne hq hWitness29 hWeightedPowerBound hY' hU₁ hU₂
  exact hM x w sc h η ε Θ U β n κ intermediateBound N q q₁ hx₁ hScaleMono.scale9 hε hS.hKeyEq hn₁ hn₂ hn₃ hn₄ hTheta hScaleMono.hThetaPowBound hLogFormLe hU₁ hU₂
    hN₁ hK₁ hK₂ I

end ZetaTheory.Base
