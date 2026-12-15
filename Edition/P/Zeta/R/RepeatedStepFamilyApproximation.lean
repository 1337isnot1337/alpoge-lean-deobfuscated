/- Reading edition
Combines repeated index sums, scale monotonicity, and a numerical bound to construct a
controlled approximation by stacked families for repeated profile layers.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.B.BetaSmallProfileApproximants
public import P.Zeta.D.DisjointCopyReplication
public import P.Zeta.W.WeightSplittingAndTaperedBlocks
public import P.Zeta.S.StepFamilyParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

private theorem profile_support_bounds {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hD : HasBandSupport η m g)
    (a : σ₀) : ∀ k, g a k ≠ 0 → 0 ≤ k ∧ k < topScaleIndex η := by
  intro k hk
  obtain ⟨h1, h2⟩ := hD.2 a k hk
  constructor
  · by_contra hneg
    have hOneLe29 : k ≤ -1 := by omega
    have hKLeNegOne : (k : ℝ) ≤ -1 := by exact_mod_cast hOneLe29
    have hKEtaNeg : (k : ℝ) * η < 0 := by nlinarith
    have hExpKEtaLtOne := Real.exp_lt_exp.mpr hKEtaNeg
    rw [Real.exp_zero] at hExpKEtaLtOne
    norm_num at h1
    linarith
  · have hl := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hl
    have hLogStrict : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h4 : Real.log 1.8 / η ≤ (topScaleIndex η : ℝ) := by
      unfold topScaleIndex
      exact Int.le_ceil _
    have h5 : ((k + 1 : ℤ) : ℝ) < ((topScaleIndex η : ℤ) : ℝ) := by
      push_cast
      linarith
    have hKSuccLtBound : k + 1 < topScaleIndex η := by exact_mod_cast h5
    omega

private theorem sum_repeated_step_indices {σ₀ : Type} [Fintype σ₀] {r : ℕ} (f : σ₀ × Fin (r + 1) → ℝ) (N : ℕ) :
    ∑ α : (σ₀ × Fin N) × Fin (r + 1), f (α.1.1, α.2) = (N : ℝ) * ∑ α : σ₀ × Fin (r + 1), f α := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

private theorem scale_hypotheses_of_le {ce c c' : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : ProfileFamilyConstruction.ProfileScaleHypotheses ce c' B x sc h) : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.threshold_le_half
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.hPowLeH
  have hOneLeHT2 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_T, hs.scaled_linear_term_le_fourth_pow, hs.hLowScale, (pow_le_pow_right₀ hT hc).trans hs.hPowLeH,
    (pow_le_pow_right₀ hOneLeHT2 hc).trans hs.lamLower, (pow_le_pow_right₀ hOneLeHT2 hc).trans hs.lambdaLe, hs.lowerBound4, ?_, hs.tauLe,
    hs.hLogBound18, (pow_le_pow_right₀ hOneLeHT2 hc).trans hs.scaleCondition, (pow_le_pow_right₀ hG hc).trans hs.lambdaLower, hs.eEq, hs.tauLower⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem scaled_cost_le_of_cost_bound {P K Wo L h X D scale13 errorTerm20 C C₇ : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (hCSevenSpec : 1 ≤ C₇) (hC : 10 * C₇ + 200 ≤ C) (hD : D ≤ h * Wo * L + h * K * X) (hPowLeExp : scale13 ≤ h)
    (hELe12 : errorTerm20 ≤ 2 * h) :
    P * (10 * (D + scale13)) + errorTerm20 ≤ h * (P * (10 * Wo)) * L + C * h * (P * K) * (X + 1) := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : P * D ≤ P * (h * Wo * L + h * K * X) := mul_le_mul_of_nonneg_left hD hP0
  have a2 : P * scale13 ≤ P * h := mul_le_mul_of_nonneg_left hPowLeExp hP0
  have hOneLePK : 1 ≤ P * K := one_le_mul_of_one_le_of_one_le hP hK
  have hPK : 0 ≤ h * (P * K) := mul_nonneg hh (by linarith)
  have hHLeHPK : h ≤ h * (P * K) := le_mul_of_one_le_right hh hOneLePK
  have hPHLeHPK : P * h ≤ h * (P * K) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hP0 hh)
    nlinarith [this]
  have a7 : 0 ≤ (C - 12) * (h * (P * K) * (X + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hPK (by linarith))
  have hTwoHPKXNonneg : 0 ≤ 2 * (h * (P * K) * X) := mul_nonneg (by norm_num) (mul_nonneg hPK hX)
  nlinarith [a1, a2, hHLeHPK, hPHLeHPK, a7, hTwoHPKXNonneg]

set_option maxHeartbeats 800000 in
theorem exists_repeated_layer_stack_approx (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N'' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ const2 em X : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → 1 ≤ x → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 →
    0 < β → β ≤ 1 / 500 → 1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → HasBandSupport η m g →
    (∀ α k, overlapsBetaWindow η β k → r ≤ g α k) → Nonempty σ₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ eq₂ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₃ → eq₂ * Real.log 2 ≤ Θ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), WeightSystem.wt (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)) η m 0 (topScaleIndex η)) *
        (eq₂ * Real.log 2) + h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    (10 * R + Θ ^ C) ^ 2 ≤ N'' → (N'' : ℝ) ≤ sc.T → N'' * (10 * (D + sc.T ^ c)) ≤ h * sc.T ^ 2 / 10 ^ 9 →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ e → e ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ const2 → const2 ≤ sc.T ^ (1 / 100 : ℝ) →
    ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃) (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) const2 em →
    ∃ S : BlockApproximationData w sc h η β r (σ₀ × Fin N'') (2 ^ eq₂) (2 ^ e₃) (fun α => taperedBlockWeight r (g α.1.1) α.2) k₀
        (h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), WeightSystem.wt (taperedBlockWeight r (g α.1.1) α.2) η r 0
            ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
          C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T)
        (10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))))
        (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T) (10 * δ + PrimePowerApproximation.lowDigitSum sc 9)
        (C * δ₁ + C * em + PrimePowerApproximation.lowDigitSum sc 9) (sc.T ^ (1 / 1000 : ℝ)) (N'' * (10 * const2 + 300)) (10 * N'' * em),
      ∃ ζ : ∀ α : (σ₀ × Fin N'') × Fin (r + 1), CellStableFamily w sc (2 ^ eq₂) ((taperedBlockWeight r (g α.1.1) α.2).toBoundedStep h η),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
        ControlledApprox S.y (StructuralData.stack fun α => (ζ α).toStructuralData)
          ((10 * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)))) := by
  obtain ⟨threshold3, C₇, hCSevenSpec, hCeSpec⟩ := exists_beta_profile_approximants hH
  refine ⟨threshold3, fun ce hce => ?_⟩
  obtain ⟨hCSeven, hCeResult⟩ := hCeSpec ce hce
  refine ⟨10 * C₇ + 200, by linarith, fun C hCLower => ?_⟩
  refine ⟨max (max (hCSeven + 1) 300) (⌈C₇⌉₊ + 2), fun cc hcc => ?_⟩
  have hC7SuccLe : hCSeven + 1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have hThreeHundredLe : 300 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have hCeilC7Le : ⌈C₇⌉₊ + 2 ≤ cc := le_trans (le_max_right _ _) hcc
  intro Θ B x w sc h η β m r σ₀ _ _ g N'' eq₂ e₃ k₀ D R o ν e U δ δ₁ const2 em X
    hS hx hSt hComparison5 hBetaPos5 hOneLeBeta3 hr1 hrm hmn hSetup17 hAdmissible22 hNonzero hk₀ hRank2 hq hq₁ heq hSizeBound8 hNPos6 D_one_pos hDPos2 xZeroBound hSumEq31 hSumPolar3 hNBound8 hND
    hUnitPoint hOrderAux5 e0 e1 δ0 hNeg hSq2 hDelta1Nonneg2 exists_related hEmNonneg2 hDeltaLe6 hUp
  have hC7Le : hCSeven ≤ cc := by omega
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : ∀ k, k ≤ cc → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneLeTheta hk).trans hSt.pow_le
  have hThetaLeT : Θ ≤ sc.T := by simpa using hThetaPowLeT 1 (by omega)
  have hTPowLeH : ∀ k, k ≤ cc → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ hOneLeT hk).trans hS.hPowLeH
  have hOneLeH : (1 : ℝ) ≤ h := by simpa using hTPowLeH 0 (by omega)
  have hhPos : (0 : ℝ) < h := by linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hStAux := hSt.hEtaPos7
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLowDigitNineNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos.le _
  set K : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hK]
    exact_mod_cast this
  have hcard : ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ) = N'' * K := by
    rw [hK]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  set a : ℝ := ((r : ℝ) + 1) * K with ha
  have hOneLeA : (1 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr hOneLeA
  have hScaleAux := scale_hypotheses_of_le hx hC7Le hS
  have hParams5 : BandScaleBounds hCSeven Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    { hSt with pow_le := (pow_le_pow_right₀ hOneLeTheta hC7Le).trans hSt.pow_le }
  have hq' : ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq₂ : ℕ) : ℝ) := by
    push_cast
    exact hq
  have hYPowMulPowLeTwoPow : sc.Y ^ sc.n * (h * sc.T) ^ hCSeven ≤ ((2 ^ e₃ : ℕ) : ℝ) := by
    push_cast
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeHT hC7Le) hY).trans hq₁
    · have h1 : sc.Y ^ sc.n * (h * sc.T) ^ hCSeven < 0 := mul_neg_of_neg_of_pos hY (pow_pos (by linarith) _)
      have h2 : (0 : ℝ) ≤ 2 ^ e₃ := by positivity
      linarith
  have hLogTwoPowLeTheta : Real.log ((2 ^ eq₂ : ℕ) : ℝ) ≤ Θ := by
    push_cast
    rw [Real.log_pow]
    exact heq
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  obtain ⟨hZetaData, ζ, hζ, hZetaAux⟩ := hCeResult Θ B x w sc h η β m r σ₀ g (2 ^ eq₂) (2 ^ e₃) k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) const2 em hScaleAux hParams5 hBetaPos5 hOneLeBeta3 hStAux hSt.scaleEta_pos_le_one hr1 hSetup17 hAdmissible22 hk₀ hmn hRank2 hq' hYPowMulPowLeTwoPow hLogTwoPowLeTheta
    hSizeBound8 hNPos6 hNonzero hrn rfl D_one_pos hDPos2 hUnitPoint hOrderAux5 δ0 hNeg hSq2 hDelta1Nonneg2 exists_related hEmNonneg2 e0 e1 hDeltaLe6 hUp
  have hOneLeNDoublePrime : (1 : ℝ) ≤ N'' := by
    have h1 : (0 : ℝ) ≤ Θ ^ C := Real.rpow_nonneg (by linarith) _
    exact (one_le_pow₀ (by linarith)).trans hSumPolar3
  have hN1 : 1 ≤ N'' := by exact_mod_cast hOneLeNDoublePrime
  have hsN : 1 ≤ Real.sqrt N'' := Real.one_le_sqrt.mpr hOneLeNDoublePrime
  have hSqrtCardEq : Real.sqrt ((r + 1) * ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ)) =
      Real.sqrt N'' * Real.sqrt a := by
    rw [hcard, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [ha]
    ring
  have hHTSqScale : ApproxRegime (h * sc.T ^ 2) sc.T (1 / sc.T) := by
    have hTSixthLeH : sc.T ^ 6 ≤ h := hTPowLeH 6 (by omega)
    have hHundredFifthLeT : (100 : ℝ) ^ 5 ≤ sc.T :=
      (pow_le_pow_left₀ (by norm_num) hΘ 5).trans (hThetaPowLeT 5 (by omega))
    have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
    have hTSqLeHTSq : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (pow_nonneg hTPos.le 2) hOneLeH
    refine ⟨by linarith, by norm_num at hHundredFifthLeT ⊢; linarith, by linarith, ?_, le_refl _, ?_, ⟨sc.ω, ?_⟩⟩
    · have hTEighthFactor : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [hTEighthFactor]
      exact mul_le_mul_of_nonneg_right hTSixthLeH (by positivity)
    · rw [div_le_one hTPos]
      exact hOneLeT
    · have e1 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        calc h * sc.T ^ 2 ≤ h * (h * sc.T ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg hhPos.le (pow_nonneg hTPos.le 2)) hOneLeH
          _ = (h * sc.T) ^ 2 := by ring
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (mul_nonneg hhPos.le (pow_nonneg hTPos.le 2)) e1 _
        _ = (h * sc.T) ^ 280 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ cc := pow_le_pow_right₀ hOneLeHT (by omega)
        _ ≤ sc.ω.Λ := hS.lambdaLe
  have hRThetaLe : 10 * R + Θ ^ C₇ ≤ sc.T := by
    set k := ⌈C₇⌉₊ with hk
    have hOneLe29 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      rw [hk]
      exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have p1 : Θ ^ C₇ ≤ Θ ^ (k + 1) := by
      calc Θ ^ C₇ ≤ Θ ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by push_cast; linarith [Nat.le_ceil C₇])
        _ = Θ ^ (k + 1) := Real.rpow_natCast _ _
    have p2 : Θ ^ 2 ≤ Θ ^ (k + 1) := pow_le_pow_right₀ hOneLeTheta (by omega)
    have hThetaPowSuccFactor : Θ ^ (k + 2) = Θ * Θ ^ (k + 1) := by ring
    have hThetaPowAddTwoLeT : Θ ^ (k + 2) ≤ sc.T := hThetaPowLeT _ (by omega)
    have hThetaPowSuccNonneg : 0 ≤ Θ ^ (k + 1) := by positivity
    have hHundredThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hΘ (by linarith)
    have hTwoThetaPowLeMul : 2 * Θ ^ (k + 1) ≤ Θ * Θ ^ (k + 1) := mul_le_mul_of_nonneg_right (by linarith) hThetaPowSuccNonneg
    linarith
  have hSumSqLeNDoublePrime : (10 * R + Θ ^ C₇) ^ 2 ≤ N'' := by
    have h1 : Θ ^ C₇ ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by linarith)
    have h2 : 0 ≤ 10 * R + Θ ^ C₇ := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Θ by linarith) C₇
      linarith
    exact (pow_le_pow_left₀ h2 (by linarith) 2).trans hSumPolar3
  have hNDLe2 : (N'' : ℝ) * (10 * (D + sc.T ^ hCSeven)) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hND
    have := pow_le_pow_right₀ hOneLeT hC7Le
    linarith
  have hTNegRpowNonneg : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hTNegRpowLeOne : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hOLeOne : o ≤ 1 := hOrderAux5.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num))
  have hOneLeC7 : 1 ≤ C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have : C₇ * Real.sqrt a ≥ 1 := one_le_mul_of_one_le_of_one_le hCSevenSpec hsa
    rw [ha, hK] at this
    linarith
  have hErrNonneg4 : 0 ≤ 10 * δ + PrimePowerApproximation.lowDigitSum sc 9 := by linarith
  have hErrNonneg7 : 0 ≤ C₇ * δ₁ + C₇ * em + PrimePowerApproximation.lowDigitSum sc 9 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) hDelta1Nonneg2
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) exists_related
    linarith
  obtain ⟨I', hI'⟩ := BlockApproximationData.replicate2 hHTSqScale N'' hN1 hRThetaLe hNBound8 hNDLe2 hSumSqLeNDoublePrime hOneLeC7 hErrNonneg4 hErrNonneg7 hZetaData
  have hW : 10 * (∑ α : σ₀ × Fin (r + 1), WeightSystem.wt (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)) η m 0 (topScaleIndex η)) =
      ∑ α : σ₀ × Fin (r + 1), WeightSystem.wt (taperedBlockWeight r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact ten_mul_wt_excess_eq_tapered_wt hStAux hr1 hrm (fun k => hSetup17.1 α.1 k) (profile_support_bounds hStAux hSetup17 α.1)
      (Nat.lt_succ_iff.mp α.2.isLt)
  have hsum : (∑ α : (σ₀ × Fin N'') × Fin (r + 1), WeightSystem.wt (taperedBlockWeight r (g α.1.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) =
      N'' * ∑ α : σ₀ × Fin (r + 1), WeightSystem.wt (taperedBlockWeight r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ :=
    sum_repeated_step_indices (fun α => WeightSystem.wt (taperedBlockWeight r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) N''
  set Wo := ∑ α : σ₀ × Fin (r + 1), WeightSystem.wt (profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2)) η m 0 (topScaleIndex η) with hOpenW
  have hTFifthLogLeTwoH : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 2 * h := by
    have e1 : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    have e2 : Real.log (h * sc.T ^ 2) = Real.log (h * sc.T) + Real.log sc.T := by
      rw [e1, Real.log_mul (by positivity) (by positivity)]
    have hLogTLeT : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos hTPos
      linarith
    have hLogHTSqLeTwoT : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
      rw [e2]
      linarith [hSt.hT]
    have hTSixthLeH2 : sc.T ^ 6 ≤ h := hTPowLeH 6 (by omega)
    calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (2 * sc.T) :=
          mul_le_mul_of_nonneg_left hLogHTSqLeTwoT (by positivity)
      _ = 2 * sc.T ^ 6 := by ring
      _ ≤ 2 * h := by linarith
  have hD' : (N'' : ℝ) * (10 * (D + sc.T ^ hCSeven)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
      h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), WeightSystem.wt (taperedBlockWeight r (g α.1.1) α.2) η r 0
          ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1) := by
    rw [hsum, hcard, ← hW]
    exact scaled_cost_le_of_cost_bound hOneLeNDoublePrime hK1 hhPos.le xZeroBound hCSevenSpec hCLower hSumEq31 (hTPowLeH hCSeven (by omega)) hTFifthLogLeTwoH
  have hSqrtNLogBound : 10 * Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T := by
    rw [hSqrtCardEq]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have inner : C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 ≤ C₇ * Real.sqrt a + 20 * Real.sqrt a := by
      linarith
    have hSqrtNNonneg : 0 ≤ Real.sqrt N'' := Real.sqrt_nonneg _
    calc 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + 20 * Real.sqrt a) * Real.log sc.T := by
          apply mul_le_mul_of_nonneg_right _ hLogTNonneg
          exact mul_le_mul_of_nonneg_left inner (by linarith)
      _ = (10 * C₇ + 200) * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T := by ring
      _ ≤ C * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLower (by positivity)) hLogTNonneg
  have hSqrtNErrorBound : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 / sc.T ≤
      10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have hInvTLeNegRpow : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hOneDivTEqRpow : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have hNegRpowLeSqrtNMul : sc.T ^ (-(9 / 10 : ℝ)) ≤ Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := le_mul_of_one_le_left hTNegRpowNonneg hsN
    have e1 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := by ring
    have e2 : 10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + 10 * (Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ))) := by ring
    rw [e1, e2, hOneDivTEqRpow]
    linarith
  have hSqrtNCardBound : Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ))) ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) := by
    rw [hSqrtCardEq]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have h0 : 0 ≤ Real.sqrt N'' * Real.sqrt a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show C₇ ≤ C by linarith) h0
    linarith
  have hUt : U - C * r - cc * Real.log sc.T ≤ U - C₇ * r - hCSeven * Real.log sc.T := by
    have h1 : C₇ * r ≤ C * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (hCSeven : ℝ) * Real.log sc.T ≤ cc * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hC7Le) hLogTNonneg
    linarith
  have hErrMono2 : C₇ * δ₁ + C₇ * em + PrimePowerApproximation.lowDigitSum sc 9 ≤ C * δ₁ + C * em + PrimePowerApproximation.lowDigitSum sc 9 := by
    have h1 : C₇ * δ₁ ≤ C * δ₁ := mul_le_mul_of_nonneg_right (by linarith) hDelta1Nonneg2
    have h2 : C₇ * em ≤ C * em := mul_le_mul_of_nonneg_right (by linarith) exists_related
    linarith
  have hNEmEq : (N'' : ℝ) * (10 * em) ≤ 10 * N'' * em := le_of_eq (by ring)
  obtain ⟨I'', hIDoublePrime⟩ := exists_step_data_relax_same_family I' hD' hSqrtNLogBound hSqrtNErrorBound hSqrtNCardBound hUt (le_refl _) hErrMono2 (le_refl _) hNEmEq
  refine ⟨I'', fun α => ζ (α.1.1, α.2), fun α => hζ _, ?_⟩
  rw [hIDoublePrime]
  have hDigitSumProdNonneg : 0 ≤ (10 * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hfin := hI' ζ _ hDigitSumProdNonneg hZetaAux
  convert hfin using 1
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hK]
  ring

end ZetaTheory.DefectVanishesOn.BlockApproximation
