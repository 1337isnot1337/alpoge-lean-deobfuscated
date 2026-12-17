/- Reading edition
Proves an offset bound by a negative power of T, positivity and inverse bounds for the
radius, and a core controlled approximation statement for weighted families.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.C.ControlledApproximationAssembly
public import P.Zeta.G.GroupedIndexReindexing
public import P.Zeta.T.TranslationFiberCounting
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

namespace CoreAssembly2

theorem node_weight_le_four3 (v : IntegralProjectivePoint) : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by
  rcases v with _ | _ <;> norm_num [nodeWeight]

theorem offset_mul_le_rpow {T τ S Λ : ℝ} (hT : 100 ≤ T) (hTauLower : 0 ≤ τ) (hτ : τ ≤ 2 / T)
    (hS : S ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) :
    4 * max Λ 0 * hKBound6 τ S ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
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
          Real.rpow_le_rpow hTauLower hTauLeInvSqrtT (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul hTPos4]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS hTauLower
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
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (by positivity [Real.rpow_nonneg hTPos4 (-(3 / 16 : ℝ))])
  have hMaxLambdaLeTPow : max Λ 0 ≤ T ^ (1 / 100 : ℝ) := max_le hΛ (Real.rpow_nonneg hTPos4 _)
  have hKBoundNonneg : 0 ≤ hKBound6 τ S := Real.sqrt_nonneg _
  calc 4 * max Λ 0 * hKBound6 τ S ≤ 4 * T ^ (1 / 100 : ℝ) * (2 * T ^ (-(3 / 16 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMaxLambdaLeTPow (by norm_num)) hk hKBoundNonneg
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos4 _))
    _ = 8 * T ^ ((1 / 100 : ℝ) + -(3 / 16 : ℝ)) := by rw [Real.rpow_add hTPos]; ring
    _ ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)) (by norm_num)

theorem radius_pos_and_inv_le (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {ϖ : ℝ} (i₀ : ℕ)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hInvBetaLeTau : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 2 / ϖ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
  have hT := sc.hundred_le_T
  have hTPos4 : 0 ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  have hβ := g.betaPos
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hTwoFifthsBetaLeVarpi : 2 / 5 * g.β ≤ ϖ := by rw [hϖ]; nlinarith
  have hVarpiPos2 : 0 < ϖ := lt_of_lt_of_le (by positivity) hTwoFifthsBetaLeVarpi
  refine ⟨hVarpiPos2, ?_⟩
  have h1 : 2 / ϖ ≤ 5 * g.β⁻¹ := by
    calc 2 / ϖ ≤ 2 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hTwoFifthsBetaLeVarpi
      _ = 5 * g.β⁻¹ := by field_simp
  have he := sc.power_bound
  have hTPowInvPos := sc.tPowInvPos
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right he hTPos4
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : 5 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos hTPos 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    nlinarith
  have h5 : (sc.T ^ 7)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg hTPos4, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hTauBound := sc.tauBound2
  linarith

end CoreAssembly2

open CoreAssembly2 in
theorem controlled_approx_core : ∀ c₀ ce : ℕ, ∃ C₀ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 2 ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ), kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → logTwoSteps = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (gridLiftInt 𝓔 N) →
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      TransferCertificate.ControlledApprox (simplexFamily (w := w) 𝓔 N ϖ R) (TransferCertificate.reweight (5 * m : ℝ≥0) id (truncatedSimplexFamily 𝓔 N ϖ R)) (PrimePowerApproximation.lowDigitSum sc 6) →
      TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
              (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
              (C * m ^ 3 * √(ε * κ) + PrimePowerApproximation.lowDigitSum sc 7)) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : GroupedIndex G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : IntegralProjectivePoint → StructuralData w (∀ α, ZMod (q α))) (ρ : IntegralProjectivePoint → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, TransferCertificate.AsympMonotone (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (liftResidues 𝓔 N) (x v)
      (StructuralData.stack fun _ : G => TransferCertificate.reweight (ρ v : ℝ≥0) id (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (δ' * √(Fintype.card (GroupedIndex G κ m)))) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
      ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : GroupedIndex G κ m, CellStableFamily w sc N₁ (tieredWeight g i₀ kl logTwoSteps (α.1.2, α.2)), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le (liftAdd (q := fun _ => N₁)) (combineNodes ϖ Rx x)
    (TransferCertificate.add (StructuralData.scaledPartitionFamily (5 * m + signedWeightSum fun v => (ρ v : ℝ≥0))) (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)))
    (C₀ * (C * m ^ 3 * √ε + δ' + e + o + PrimePowerApproximation.lowDigitSum sc 7) * √(Fintype.card (GroupedIndex G κ m))) := by
  intro c₀ ce
  obtain ⟨C₁, hC₁⟩ := controlled_approx_of_wide_scale c₀ ce
  refine ⟨2 * C₁ + 100, ?_⟩
  intro C c hC hc w sc g hBalance hValid hGAux hGPowLeLambda he hScaleOk ε Θ m κ hε hEpsLeOne hη hκ hm hmn hmLeTheta hKappaLeTheta hInvEpsLe hParamBound hΘ hThetaAux hThetaLeT
    ϖ i₀ kl logTwoSteps hkLeLam hKTwoLower hϖ hVarpiLower hVarpiUpper N _ hNotLt2 hDataBound 𝓔 hMatrixDef hinj hBounded3 R hR1 hRLeVarpiT hControlledApprox hLiftComparison hUniformBound13 G _ _ _ q _ x ρ δ' S Λ e
    hG hS hΛ hρ hq hPairEstimate2 Rx o hzApprox hx N₁ _ hN₁ hN₁' ζ hζ
  classical
  have h1 := hC₁ C c hC (by omega) w sc g hBalance hValid he.ge hGAux hGPowLeLambda hScaleOk ε Θ m κ hε hEpsLeOne hη hκ hm hmn hmLeTheta hKappaLeTheta
    hInvEpsLe hParamBound hΘ hThetaAux hThetaLeT ϖ i₀ kl logTwoSteps hkLeLam hKTwoLower hϖ hVarpiLower hVarpiUpper N hNotLt2 hDataBound 𝓔 hMatrixDef hinj hBounded3 R hR1 hRLeVarpiT hControlledApprox hLiftComparison G q x ρ
    δ' S Λ e hG hS hΛ hρ hq hPairEstimate2 Rx o hzApprox hx
  have h2 := le_of_forall_group (w := w) (N₁ := N₁) 𝓔 (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (fun α => (ζ α).toStructuralData) (5 * m : ℝ≥0)
    ((5 * m : ℝ≥0) + signedWeightSum fun v => (ρ v : ℝ≥0)) (C * m ^ 3 * √(ε * κ) + PrimePowerApproximation.lowDigitSum sc 7)
    (fun g' => hUniformBound13 N₁ hN₁ hN₁' (fun β => ζ ((g', β.1), β.2)) (fun β => hζ _))
  have hT := sc.hundred_le_T
  have hTPos4 : 0 ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  have hOneLeKappa2 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLeKappa : (1 : ℝ) ≤ κ := by exact_mod_cast hOneLeKappa2
  have hOneLeCardG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hIndexCardEq : (Fintype.card (GroupedIndex G κ m) : ℝ) = Fintype.card G * κ * (m + 1) := by
    simp only [GroupedIndex, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(Fintype.card (GroupedIndex G κ m) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at h1 ⊢
  have hOneLeMSucc : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hOneLeKappaMulMSucc : (1 : ℝ) ≤ κ * (m + 1) := one_le_mul_of_one_le_of_one_le hOneLeKappa hOneLeMSucc
  have hM1 : (1 : ℝ) ≤ Fintype.card (GroupedIndex G κ m) := by
    rw [hIndexCardEq]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeCardG hOneLeKappa) hOneLeMSucc
  have hP1 : 1 ≤ P := by
    rw [hP, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hM1
  have hP0 : 0 ≤ P := by linarith
  have hSqrtCardGLeP : √(Fintype.card G : ℝ) ≤ P := by
    rw [hP]; apply Real.sqrt_le_sqrt; rw [hIndexCardEq, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeKappaMulMSucc
  have hSqrtCardMulLeSqrtEpsP : √(Fintype.card G : ℝ) * √(ε * κ) ≤ √ε * P := by
    rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul hε.le]
    apply Real.sqrt_le_sqrt
    rw [hIndexCardEq]
    have h0 : 0 ≤ ε * (Fintype.card G * κ) := by positivity
    calc (Fintype.card G : ℝ) * (ε * κ) = ε * (Fintype.card G * κ) * 1 := by ring
      _ ≤ ε * (Fintype.card G * κ) * (m + 1) := mul_le_mul_of_nonneg_left hOneLeMSucc h0
      _ = ε * (Fintype.card G * κ * (m + 1)) := by ring
  have hCMulMCubeNonneg : 0 ≤ (C : ℝ) * m ^ 3 := by positivity
  have hB1 : √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ)) ≤ (C : ℝ) * m ^ 3 * √ε * P := by
    calc √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ))
        = (C : ℝ) * m ^ 3 * (√(Fintype.card G : ℝ) * √(ε * κ)) := by ring
      _ ≤ (C : ℝ) * m ^ 3 * (√ε * P) := mul_le_mul_of_nonneg_left hSqrtCardMulLeSqrtEpsP hCMulMCubeNonneg
      _ = (C : ℝ) * m ^ 3 * √ε * P := by ring
  have : Nonempty ↥𝓔 := hMatrixDef.to_subtype
  obtain ⟨uniformCopy, -, -, hCopyBound, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy (∀ α, ZMod (q α)) ∅
  obtain ⟨E2, -, -, hPairCopyBound, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy ((∀ α, ZMod (q α)) × (G → weightedSimplex 𝓔 N)) ∅
  have hKBoundZero : hKBound6 0 S = 0 := by
    simp [hKBound6, Real.zero_rpow (show (3 : ℝ) / 4 ≠ 0 by norm_num)]
  have he0 : 0 ≤ e := by
    have := hPairEstimate2 none uniformCopy uniformCopy hCopyBound hCopyBound 0 le_rfl zero_le_one
      (AuxiliaryTheory.PrimeCoordinates.Locality.prob_eq_zero fun o h => h rfl).le
    rw [hKBoundZero, dist_self, mul_zero, add_zero] at this
    exact this
  have hONonneg : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hzApprox none uniformCopy hCopyBound
    exact dist_nonneg.trans hu
  have hDeltaPrimeNonneg : 0 ≤ δ' := by
    have := (hx none).2 (fun o => (E2 o).1) (fun o => (E2 o).2) hPairCopyBound
    have h0 : 0 ≤ δ' * P := by rw [hP]; exact dist_nonneg.trans this
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (lt_of_lt_of_le one_pos hP1)))
  have hDigitSevenNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 := Real.rpow_nonneg hTPos4 _
  obtain ⟨hVarpiPos2, hVarpiBound⟩ := radius_pos_and_inv_le sc g i₀ hϖ hBalance.1.2
  have hVarpiStrictPos : 0 < ϖ := by exact_mod_cast hVarpiPos2
  have hCert : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hz : ∀ i : Fin 3, TransferCertificate.AsympMonotone (StructuralData.smul (nodeWeight (nodeChoices i)) (x (nodeChoices i))) S (4 * max Λ 0) (4 * e) := by
    intro i
    refine TransferCertificate.asympMonotone_mono (TransferCertificate.asympMonotone_smul3 _ (hPairEstimate2 _)) ?_ ?_
    · have h4 := node_weight_le_four3 (nodeChoices i)
      have hc0 : (0 : ℝ) ≤ (nodeWeight (nodeChoices i) : ℝ) := NNReal.coe_nonneg _
      calc ((nodeWeight (nodeChoices i) : ℝ≥0) : ℝ) * Λ ≤ (nodeWeight (nodeChoices i) : ℝ) * max Λ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
        _ ≤ 4 * max Λ 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right (node_weight_le_four3 _) he0
  have hRxEstimate := TransferCertificate.asympMonotone_saturated three_injective hCert (by norm_num) hVarpiStrictPos Rx
    (z := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (x (nodeChoices i))) hz
  have hM := TransferCertificate.asympMonotone_smul3 3 hRxEstimate
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨tau, hTauEq⟩ : ∃ tau : ℝ, tau = ((Fintype.card (GroupedIndex G κ m) * N₁ : ℕ) : ℝ) / N := ⟨_, rfl⟩
  have hTauNonneg5 : 0 ≤ tau := by rw [hTauEq]; positivity
  have hCardMulLeTauN : ((Fintype.card (GroupedIndex G κ m) * N₁ : ℕ) : ℝ) ≤ tau * N := by rw [hTauEq]; exact (div_mul_cancel₀ _ hNPos.ne').ge
  have hTauLeTwoDivT : tau ≤ 2 / sc.T := by
    rw [hTauEq, div_le_div_iff₀ hNPos hTPos]
    push_cast
    rw [hIndexCardEq]
    have a1 : (κ : ℝ) * m ≤ ((κ : ℝ) * m) ^ C := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeKappa hm1) (by omega)
    have a2 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C by omega))
    have a3 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 hc
    have hScaledTSqBound : (N₁ : ℝ) * (κ * m) * sc.T ^ 2 ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
      calc (N₁ : ℝ) * (κ * m) * sc.T ^ 2 = N₁ * 1 * (κ * m) * sc.T ^ 2 := by ring
        _ ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by gcongr
    have hMSuccLeTwiceM : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc (Fintype.card G : ℝ) * κ * (m + 1) * N₁ * sc.T ≤ sc.T * κ * (2 * m) * N₁ * sc.T := by gcongr
      _ = 2 * ((N₁ : ℝ) * (κ * m) * sc.T ^ 2) := by ring
      _ ≤ 2 * N := by linarith
  have hTauLeOne3 : tau ≤ 1 := hTauLeTwoDivT.trans (by rw [div_le_one hTPos]; linarith)
  have hSizeEstimate := card_filter_bad_shifts_le (N := N) (N₁ := N₁) 𝓔 q hCardMulLeTauN
  have hact : ∀ d : GroupedIndex G κ m → ZMod N₁,
      Function.Bijective fun a : (∀ α, ZMod (q α)) => liftAdd (q := fun _ => N₁) a d := by
    intro d
    have : (fun a : (∀ α, ZMod (q α)) => liftAdd (q := fun _ => N₁) a d) =
        fun a => a + fun α => (((d α).val : ℕ) : ZMod (q α)) := by
      funext a α; rfl
    rw [this]; exact (Equiv.addRight _).bijective
  have h3 := TransferCertificate.le_compose_of_mostly_eq (combine3 := liftAdd (q := fun _ => N₁)) h1 h2 hact hTauNonneg5 hTauLeOne3
    (by convert hSizeEstimate using 4) hM
  have hKBoundLeEightDigitSeven : 4 * max Λ 0 * hKBound6 tau S ≤ 8 * PrimePowerApproximation.lowDigitSum sc 7 := offset_mul_le_rpow hT hTauNonneg5 hTauLeTwoDivT hS hΛ
  refine TransferCertificate.le_mono_error2 h3 ?_
  have hKBoundNonneg : 0 ≤ hKBound6 tau S := Real.sqrt_nonneg _
  have f2 : √(Fintype.card G : ℝ) * PrimePowerApproximation.lowDigitSum sc 7 ≤ PrimePowerApproximation.lowDigitSum sc 7 * P :=
    (mul_le_mul_of_nonneg_right hSqrtCardGLeP hDigitSevenNonneg).trans_eq (mul_comm _ _)
  have hELeEMulP : e ≤ e * P := le_mul_of_one_le_right he0 hP1
  have hDigitSevenLeMulP : PrimePowerApproximation.lowDigitSum sc 7 ≤ PrimePowerApproximation.lowDigitSum sc 7 * P := le_mul_of_one_le_right hDigitSevenNonneg hP1
  have hSqrtEpsNonneg : 0 ≤ √ε := Real.sqrt_nonneg _
  have g1 : 0 ≤ (C₁ : ℝ) * ((C : ℝ) * m ^ 3 * √ε) * P := by positivity
  have g2 : 0 ≤ (C₁ : ℝ) * e * P := by positivity
  have hDeltaPrimeMulPNonneg : 0 ≤ δ' * P := mul_nonneg hDeltaPrimeNonneg hP0
  have hOMulPNonneg : 0 ≤ o * P := mul_nonneg hONonneg hP0
  have hCMCubeSqrtEpsPNonneg : 0 ≤ (C : ℝ) * m ^ 3 * √ε * P := by positivity
  have hEMulPNonneg : 0 ≤ e * P := mul_nonneg he0 hP0
  have hDigitSevenMulPNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 * P := mul_nonneg hDigitSevenNonneg hP0
  push_cast
  linarith only [hB1, f2, hELeEMulP, hDigitSevenLeMulP, hVarpiBound, hKBoundLeEightDigitSeven, g1, g2, hDeltaPrimeMulPNonneg, hOMulPNonneg, hCMCubeSqrtEpsPNonneg, hEMulPNonneg, hDigitSevenMulPNonneg]

end ZetaTheory.BlockIndex3
