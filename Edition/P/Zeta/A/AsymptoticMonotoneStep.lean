/- Reading edition
Bounds the offset by a power of T and the inverse radius by a low-digit sum, then proves
asymptotic monotonicity with an auxiliary modulus.
-/

module
public import P.Zeta.D.DigitLiftConstantExistence
public import P.Zeta.C.CocycleTransferBounds
public import P.Zeta.F.FilterFamilyWittFiltration
public import P.Zeta.R.ReweightedFilterWittFiltration
public import P.Zeta.Z.ZeroRowBaseCase
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

namespace MonotoneStep

theorem offset_le_rpow {T τ S : ℝ} (hT : 100 ≤ T) (hTauNonneg : 0 ≤ τ) (hτ : τ ≤ 2 / T) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    hKBound6 τ S ≤ 2 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have hTPos4 : 0 ≤ T := by linarith
  have hTPos : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt hTPos4
  have hTwoLeSqrtT : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSqrtTPos : 0 < √T := by linarith
  have hTwoDivTLeInvSqrt : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hTPos4, ← Real.sqrt_eq_rpow, div_le_iff₀ hTPos]
    calc (2 : ℝ) ≤ √T := hTwoLeSqrtT
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hSqrtTPos.ne', hsq]
  have hTauLeInvSqrtT : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans hTwoDivTLeInvSqrt
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hTauNonneg hTauLeInvSqrtT (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul hTPos4]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS hTauNonneg
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hTauLeInvSqrtT (Real.rpow_nonneg hTPos4 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add hTPos _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hNegThreeSixteenthsSq : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4]; norm_num
  have hk : hKBound6 τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold hKBound6
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, hNegThreeSixteenthsSq]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos4 _))
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)) (by norm_num))

theorem radius_pos_inv_le (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {ϖ : ℝ} (i₀ : ℕ) (hT : 2500 ≤ sc.T)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hInvBetaLe2 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 1000 / ϖ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
  have hTPos4 : 0 ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  have hβ := g.betaPos
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hVarpiLower2 : 2 / 5 * g.β ≤ ϖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hex hβ.le
    linarith
  have hVarpiPos2 : 0 < ϖ := lt_of_lt_of_le (by positivity) hVarpiLower2
  refine ⟨hVarpiPos2, ?_⟩
  have h1 : 1000 / ϖ ≤ 2500 * g.β⁻¹ := by
    calc 1000 / ϖ ≤ 1000 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hVarpiLower2
      _ = 2500 * g.β⁻¹ := by field_simp; ring
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.power_bound hTPos4
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos4) h2 4
  have h4 : 2500 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos hTPos 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    linarith [mul_le_mul_of_nonneg_right hT h7.le]
  have h5 : (sc.T ^ 7)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg hTPos4, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hScaleEstimate := sc.tauBound2
  linarith

theorem pow_le_rpow_inv {Θ T : ℝ} {C j : ℕ} (hΘ : 1 ≤ Θ) (hThetaLeT : Θ ^ (1000 * C) ≤ T) (hj : j ≤ C) :
    Θ ^ j ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ j := by positivity
  have h1 : (Θ ^ j) ^ 1000 ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by omega)).trans hThetaLeT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at h2
  convert h2 using 2
  norm_num

end MonotoneStep

open MonotoneStep in
theorem asympMonotone_with_aux_modulus : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {ε Θ : ℝ} {κ m N q' : ℕ} [NeZero N] [NeZero q']
      {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {ϖ : ℝ≥0} {R i₀ kl logTwoSteps : ℕ},
    ScaleConditions2 c sc g → PrimePowerApproximation.isAdmissible2 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (gridLiftInt 𝓔 N) →
    (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ m → (q' : ℝ) * sc.T ^ c ≤ N →
    TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7) →
    ∀ ζ : ∀ β : CoordIndex2 κ 0, CellStableFamily w sc q' (windowIndicatorSum g i₀ kl logTwoSteps β), (∀ β, PrimePowerApproximation.CellApproximationBounds (ζ β)) →
    Le (translate5 (k := 0) 𝓔 N (N₁ := q')) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
      (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - 0 : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + 0 : ℕ) : ℝ≥0) (StructuralData.stack fun β => (ζ β).toStructuralData)))
      (C₁ * ((m + 1) * PrimePowerApproximation.lowDigitSum sc 7)) := by
  obtain ⟨thetaLinearSeparation, approximation_at_zero⟩ := exists_const_digit_lift_approx
  refine ⟨4 * thetaLinearSeparation + 208, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m N q' _ _ 𝓔 ϖ R i₀ kl logTwoSteps hBalance hScaleOk hε hκ hmLeTheta hKappaLe hΘ hThetaLowerAux hThetaLeT hϖ hR1 hSqBound
    hinj hCoeffAbsBound hLogNLe3 hTLe14 hThetaBound8 hm hq' hLiftComparison ζ hζ
  have hEightLeC : 8 ≤ C := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTwoThousandFiveHundredLeT : (2500 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2500 : ℝ) ≤ 10 ^ 4).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 4 ≤ 10 ^ 5000)) hScaleOk.1
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hDigitSevenNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 := Real.rpow_nonneg hTPos4 _
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT5 (by omega)
  have hLogTLeTheta : Real.log sc.T ≤ Θ := (Real.log_le_log hTPos (hTLeTPow.trans hTLe14)).trans hLogNLe3
  have hS : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) := MonotoneStep.pow_le_rpow_inv hOneLeTheta hThetaBound8 le_rfl
  have hThetaLeTPow : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa using MonotoneStep.pow_le_rpow_inv (j := 1) hOneLeTheta hThetaBound8 (by omega)
  have hThetaCubeLeTPow : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := MonotoneStep.pow_le_rpow_inv hOneLeTheta hThetaBound8 (by omega)
  have hKappaMulSuccLeTPow : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hKappaLe (by linarith) (by positivity) (by linarith)
    have e2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      have : Θ + 1 ≤ Θ * Θ := by nlinarith only [hΘ]
      calc Θ * (Θ + 1) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 3 := by ring
    linarith
  have hLogNLeTPow : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := hLogNLe3.trans hThetaLeTPow
  have hF : 100 ≤ ⌊sc.T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hOneLeFloorT : (1 : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊sc.T⌋₊ by omega)
  have hFloorTLeT : (⌊sc.T⌋₊ : ℝ) ≤ sc.T := Nat.floor_le hTPos4
  have hTLeTwiceFloorT : sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one sc.T
    linarith
  obtain ⟨secondaryModulus, hNPrimeEq⟩ : ∃ secondaryModulus : ℕ, secondaryModulus = q' * ⌊sc.T⌋₊ ^ 8 := ⟨_, rfl⟩
  have hNPrimeNeZero : secondaryModulus ≠ 0 := by rw [hNPrimeEq]; exact mul_ne_zero (NeZero.ne q') (pow_ne_zero _ (by omega))
  have : NeZero secondaryModulus := ⟨hNPrimeNeZero⟩
  have hNPrimeCast : (secondaryModulus : ℝ) = q' * (⌊sc.T⌋₊ : ℝ) ^ 8 := by rw [hNPrimeEq]; push_cast; ring
  have hNPrimeMulTFourthLeN : (secondaryModulus : ℝ) * sc.T ^ 4 ≤ N := by
    rw [hNPrimeCast]
    have a1 : (⌊sc.T⌋₊ : ℝ) ^ 8 ≤ sc.T ^ 8 := pow_le_pow_left₀ (by positivity) hFloorTLeT 8
    have a2 : sc.T ^ 12 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 hc
    have hQNonneg2 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    calc (q' : ℝ) * (⌊sc.T⌋₊ : ℝ) ^ 8 * sc.T ^ 4 ≤ q' * sc.T ^ 8 * sc.T ^ 4 := by gcongr
      _ = q' * sc.T ^ 12 := by ring
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left a2 hQNonneg2
      _ ≤ N := hq'
  have hLogNPrimeLeTheta : Real.log secondaryModulus ≤ Θ := by
    have hOneLeNPrime : (1 : ℝ) ≤ secondaryModulus := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNPrimeNeZero
    have : (secondaryModulus : ℝ) ≤ N := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ hOneLeT5 : (1 : ℝ) ≤ sc.T ^ 4) (by linarith : (0 : ℝ) ≤ secondaryModulus)
      linarith
    exact (Real.log_le_log (by linarith) this).trans hLogNLe3
  have hZeroMapInjective : Function.Injective (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus) := by
    intro x y hxy
    have hx0 := Finset.mem_singleton.mp x.1.2
    have hy0 := Finset.mem_singleton.mp y.1.2
    refine Prod.ext (Subtype.ext (hx0.trans hy0.symm)) (funext fun α => ?_)
    have h := congrFun hxy α
    simp only [gridLiftInt, hx0, hy0, Pi.zero_apply, mul_zero, zero_add, Nat.cast_inj] at h
    exact ZMod.val_injective _ h
  have hB0 : ∀ x α, |(gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus x α : ℝ)| ≤ secondaryModulus := by
    intro x α
    have hx0 := Finset.mem_singleton.mp x.1.2
    simp only [gridLiftInt, hx0, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  have hUniformLe : ∀ v, Le (addLowerEncoding 𝓔 N ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))
      (TransferCertificate.reweight (gapWeight m 0 v) id (filterFamily (w := w) 0 v (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus))) (PrimePowerApproximation.lowDigitSum sc 7) :=
    fun v => addLowerEncoding_le_filterFamily hScaleOk (by omega) hinj hZeroMapInjective hB0 hNPrimeMulTFourthLeN hLogNLeTPow hKappaMulSuccLeTPow v
  obtain ⟨hVarpiPos2, hBalanceEstimate⟩ := MonotoneStep.radius_pos_inv_le sc g i₀ hTwoThousandFiveHundredLeT hϖ hBalance.1.2
  have hVarpiLower2 : 0 < ϖ := by exact_mod_cast hVarpiPos2
  have ho : 100 / (ϖ : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 7 :=
    (div_le_div_of_nonneg_right (by norm_num) hVarpiPos2.le).trans hBalanceEstimate
  have hInvTLeLowDigitSum : (sc.T)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hmono : ∀ {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {rate : ℝ},
      TransferCertificate.HasUniformBoundedApproximation y rate (sc.T)⁻¹ → TransferCertificate.HasUniformBoundedApproximation y rate (PrimePowerApproximation.lowDigitSum sc 7) :=
    fun h X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans hInvTLeLowDigitSum⟩
  have hSmulApproximation : ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) ((R : ℝ) / ϖ) (PrimePowerApproximation.lowDigitSum sc 7) :=
    fun v => hmono (MonotoneStep.filterFamily_witt_filtered hΘ hKappaLe hmLeTheta hm hEightLeC hThetaLowerAux hVarpiPos2 hR1 hinj hCoeffAbsBound hLogNLe3 hLogTLeTheta v)
  obtain ⟨hLow, hConstantTerm, R₀, hPartition⟩ := MonotoneStep.reweighted_filterFamily_witt_filtered (w := w) (sc := sc) (κ := κ) (m := m) (secondaryModulus := secondaryModulus)
    hΘ hKappaLe hmLeTheta hEightLeC hVarpiPos2 hR1 hLogNPrimeLeTheta hLogTLeTheta
  obtain ⟨hFirstEstimate, hSecondEstimate⟩ := MonotoneStep.zero_rows_base_case (w := w) (sc := sc) (g := g) (κ := κ) (secondaryModulus := secondaryModulus) (N₁ := q')
    (R := R) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hVarpiLower2 hBalanceEstimate
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (0 + 1) * q' : ℕ) : ℝ) / secondaryModulus := ⟨_, rfl⟩
  have hNPrimePos2 : (0 : ℝ) < secondaryModulus := by exact_mod_cast Nat.pos_of_ne_zero hNPrimeNeZero
  have hTauNonneg : 0 ≤ τ := by rw [hτ]; positivity
  have hKappaMulQLeTauNPrime : ((κ * (0 + 1) * q' : ℕ) : ℝ) ≤ τ * secondaryModulus := by rw [hτ]; exact (div_mul_cancel₀ _ hNPrimePos2.ne').ge
  have hKappaLeFloorT : (κ : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by
    have hKappaLeT : (κ : ℝ) ≤ sc.T := hKappaLe.trans ((le_self_pow₀ hOneLeTheta (by omega)).trans hThetaLeT)
    exact_mod_cast Nat.le_floor hKappaLeT
  have hTauLeTwoDivT : τ ≤ 2 / sc.T := by
    rw [hτ, div_le_div_iff₀ hNPrimePos2 hTPos, hNPrimeCast]
    push_cast
    have hQNonneg2 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hFloorTSqLePowEight : (⌊sc.T⌋₊ : ℝ) ^ 2 ≤ (⌊sc.T⌋₊ : ℝ) ^ 8 := pow_le_pow_right₀ hOneLeFloorT (by norm_num)
    have e1 : (κ : ℝ) * sc.T ≤ (⌊sc.T⌋₊ : ℝ) * (2 * (⌊sc.T⌋₊ : ℝ)) :=
      mul_le_mul hKappaLeFloorT hTLeTwiceFloorT hTPos4 (by positivity)
    have e2 : (κ : ℝ) * sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) ^ 8 := by nlinarith only [e1, hFloorTSqLePowEight]
    have hScaledEstimate := mul_le_mul_of_nonneg_left e2 hQNonneg2
    linarith
  have hτ1 : τ ≤ 1 := hTauLeTwoDivT.trans (by rw [div_le_one hTPos]; linarith)
  have hk := MonotoneStep.offset_le_rpow hT hTauNonneg hTauLeTwoDivT hS
  have h := approximation_at_zero (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := 0) (N := N) (secondaryModulus := secondaryModulus) (N₁ := q')
    (𝓔 := 𝓔) (targetEquations := ({0} : Finset (CoordIndex2 κ 0 → ℤ))) (ϖ := ϖ) (R := R) (R₀ := R₀) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps)
    (δ := PrimePowerApproximation.lowDigitSum sc 7) (δ' := PrimePowerApproximation.lowDigitSum sc 7) (o := PrimePowerApproximation.lowDigitSum sc 7) (e := PrimePowerApproximation.lowDigitSum sc 7) (S := Θ ^ C) (τ := τ)
    hScaleOk (by omega) hVarpiLower2 ho hS hinj hZeroMapInjective (Finset.singleton_nonempty 0) hSmulApproximation (fun v => hmono (hLow v))
    (fun v => hmono (hConstantTerm v)) hDigitSevenNonneg hDigitSevenNonneg hDigitSevenNonneg hUniformLe hLiftComparison hTauNonneg hτ1 hKappaMulQLeTauNPrime (hmono hPartition) hFirstEstimate ζ hζ (hSecondEstimate ζ)
  refine TransferCertificate.le_mono_error2 h ?_
  have hWeightedLowDigitBound : 100 * (m : ℝ) * hKBound6 τ (Θ ^ C) ≤ 100 * m * (2 * PrimePowerApproximation.lowDigitSum sc 7) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have g1 : 0 ≤ (m : ℝ) * PrimePowerApproximation.lowDigitSum sc 7 := by positivity
  have g2 : 0 ≤ (thetaLinearSeparation : ℝ) * ((m : ℝ) * PrimePowerApproximation.lowDigitSum sc 7) := by positivity
  push_cast
  linarith only [hWeightedLowDigitBound, g1, g2, hDigitSevenNonneg]

end ZetaTheory.BlockIndex3.Supply
