/- Reading edition
Uses the main transfer hypothesis to obtain constants under which, given suitable moduli
and vanishing weight data, the approximation needed for the cone statement holds.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.M.MainApproximationAssembly
public import P.Zeta.N.NodeCombinationScalingLemmas
public import P.Zeta.S.StackedApproximationDescent
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.S.StackedBoxSumReindexing
public import P.Zeta.S.ScaleHypothesisConsequences
public import P.Zeta.M.ModuliSizeConsequences
public import P.Zeta.M.ModulusGrowthBounds
public import P.Zeta.E.ErrorBudgetBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem cone_approx_of_transfer_structure (hTS : BlockIndex3.MainApproximation) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ (q q' N₁ R : ℕ) [NeZero q] [NeZero q'] [NeZero N₁],
      Θ ^ ((c : ℝ) * Θ) ≤ N₁ → (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q' → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q ^ c ≤ sc.T → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ →
      (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 3 →
    ∀ (J : w.VanishingWeights sc q (bandIndicatorProfile2 g f))
      (family9 : ∀ α : Unit × Fin (m + 1),
        w.VanishingWeights sc N₁ (BlockIndex3.tieredWeight g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Le liftAdd (singleWeightNodeFamily m k J q' ϖ R)
        (StructuralData.addFamily (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily ((5 * r - k : ℕ) : ℝ≥0))
          (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (family9 α).toRationalApproximantFamily.toStructuralData))) (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hE⟩ := BlockIndex3.main_approximation_assembly hTS
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C₀, auxExponent, auxDepth, hE⟩ := hE ce hce
  let C : ℕ := 2 * (A + C₀ + auxExponent + 10)
  let c : ℕ := 10 ^ 5 * (A + C₀ + C + auxExponent + auxDepth + 10) ^ 2
  refine ⟨C, c, ?_⟩
  intro w sc g hBalance hValid hBetaTPowLeG hScaleOk hGPowLeLambda he Θ r m k hm hkRange hrn hrAux hΘ hThetaPowLeT hNormY hBetaT hη ϖ i₀ hi₀ hIZeroBound hϖ f hfSpec hf
    q q' N₁ R _ _ _ hN₁ hq' hq hLogQLe12 hTauQPrimeLower hQAux13 hR hRLe11 J family9
  let ε : ℝ := Θ ^ (-(C : ℝ))
  let κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊
  let scaleMax : ℝ := max (Real.log q) (Θ ^ (2 * C + 2 + auxExponent))
  let ρ : IntegralProjectivePoint → ℕ := fun v => match v with
    | none => k
    | some _ => 0
  have hρ : ∀ v, ((ρ v : ℕ) : ℝ≥0) = rootNodeWeight k v := by
    intro v; cases v <;> simp [ρ, rootNodeWeight]
  let kl : ℕ := ⌈(C : ℝ) * Real.log Θ / g.η⌉₊
  let stepCount : ℕ := ⌈Real.log 2 / g.η⌉₊
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaleOk.1
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hX1 : 1 ≤ A + C₀ + C + auxExponent + auxDepth + 10 := by omega
  have hFiveCLe : 10 ^ 5 * (A + C₀ + C + auxExponent + auxDepth + 10) ≤ c := by
    show _ ≤ 10 ^ 5 * (A + C₀ + C + auxExponent + auxDepth + 10) ^ 2
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have hcDef : c = 10 ^ 5 * (A + C₀ + C + auxExponent + auxDepth + 10) ^ 2 := rfl
  have hMulLeC : ∀ a b : ℕ, a ≤ 10 ^ 4 * (A + C₀ + C + auxExponent + auxDepth + 10) → b ≤ A + C₀ + C + auxExponent + auxDepth + 10 → a * b ≤ c := by
    intro a b ha hb
    calc a * b ≤ (10 ^ 4 * (A + C₀ + C + auxExponent + auxDepth + 10)) * (A + C₀ + C + auxExponent + auxDepth + 10) := Nat.mul_le_mul ha hb
      _ ≤ c := by
        rw [hcDef, sq, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hProductLeC : (2 * C + 2 + auxExponent) * auxDepth ≤ c := hMulLeC _ _ (by omega) (by omega)
  have hSumLeC : (4 * C + 6) * auxExponent + 2 * C + 2 * auxDepth ≤ c := by
    have e1 : (4 * C + 6) * auxExponent ≤ (6 * C + 2 * auxDepth + 6) * auxExponent := Nat.mul_le_mul_right _ (by omega)
    have e2 : (6 * C + 2 * auxDepth + 6) * (auxExponent + 1) = (6 * C + 2 * auxDepth + 6) * auxExponent + (6 * C + 2 * auxDepth + 6) := by ring
    have hRootApplied := hMulLeC (6 * C + 2 * auxDepth + 6) (auxExponent + 1) (by omega) (by omega)
    omega
  have hThreeEightLeC : 3 ^ 8 * (A + C₀ + 10) ≤ c := by omega
  have hThousandLeC : 1000 * (2 * C + 2) ≤ c := by omega
  have hAuxDepthLeC : auxDepth ≤ c := by omega
  have hTwoThousandLeC : 2000 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hThetaLeRoot : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg hThetaPos.le c) hThetaPowLeT (inv_nonneg.mpr hc0.le)
    rwa [Real.pow_rpow_inv_natCast hThetaPos.le (by omega : c ≠ 0)] at h
  have hThetaPowLeRoot : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    intro a ha
    have h1 : Θ ^ a ≤ (sc.T ^ ((c : ℝ)⁻¹)) ^ a := pow_le_pow_left₀ hThetaPos.le hThetaLeRoot a
    rw [← Real.rpow_natCast (sc.T ^ _) a, ← Real.rpow_mul hTPos.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT ?_)
    rw [inv_mul_le_iff₀ hc0]
    have : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast ha
    push_cast at this; linarith
  have hThetaPowMono : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b h => pow_le_pow_right₀ hOneLeTheta h
  have hEpsInvEq : ε⁻¹ = Θ ^ C := by
    simp only [ε]; rw [Real.rpow_neg hThetaPos.le, inv_inv, Real.rpow_natCast]
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hThetaPos _
  have hEpsLeTenth : ε ≤ 1 / 10 := by
    have h1 : (1 : ℝ) ≤ Θ ^ C := one_le_pow₀ hOneLeTheta
    have h2 : (100 : ℝ) ≤ Θ ^ C := le_trans hΘ (by simpa using hThetaPowMono 1 C (by omega))
    have : ε = (Θ ^ C)⁻¹ := by rw [← hEpsInvEq, inv_inv]
    rw [this]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hOneLeKappa : 1 ≤ κ := by
    have : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have hKappaLe2 : (κ : ℝ) ≤ 2 * Θ ^ (2 * C) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε⁻¹ ^ 2 by positivity)
    have h2 : ε⁻¹ ^ 2 = Θ ^ (2 * C) := by rw [hEpsInvEq, ← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ hOneLeTheta
    simp only [κ]; rw [h2] at h1 ⊢; linarith
  have hThetaPowLeAux2 : Θ ^ (2 * C + 2 + auxExponent) ≤ scaleMax := le_max_right _ _
  have hThetaPowLeAux : ∀ a : ℕ, a ≤ 2 * C + 2 + auxExponent → Θ ^ a ≤ scaleMax := fun a h => (hThetaPowMono a _ h).trans hThetaPowLeAux2
  have hThetaLeAux : Θ ≤ scaleMax := by simpa using hThetaPowLeAux 1 (by omega)
  have hmLeR : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
  have hmn : m ≤ sc.n := by omega
  have hmLeAux : (m : ℝ) ≤ scaleMax := by linarith
  have hFrameCardEq : (Fintype.card (BlockIndex3.GroupedIndex Unit κ m) : ℝ) = κ * (m + 1) := by
    simp [BlockIndex3.GroupedIndex]
  have hKappaMLe : (κ : ℝ) * (m + 1) ≤ Θ ^ (2 * C + 2) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
    have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    calc (κ : ℝ) * (m + 1) ≤ (2 * Θ ^ (2 * C)) * (2 * Θ) := by gcongr
      _ = 4 * Θ * Θ ^ (2 * C) := by ring
      _ ≤ Θ * Θ * Θ ^ (2 * C) := by gcongr; linarith
      _ = Θ ^ (2 * C + 2) := by ring
  have hKappaLeAux : (κ : ℝ) ≤ scaleMax := by
    have : (κ : ℝ) ≤ κ * (m + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith [hThetaPowLeAux (2 * C + 2) (by omega)]
  have hFrameCardLeAux : (Fintype.card (BlockIndex3.GroupedIndex Unit κ m) : ℝ) ≤ scaleMax := by
    rw [hFrameCardEq]; linarith [hThetaPowLeAux (2 * C + 2) (by omega)]
  have hEpsInvLeAux : ε⁻¹ ≤ scaleMax := by rw [hEpsInvEq]; exact hThetaPowLeAux C (by omega)
  have hNLogYLeAux : sc.n * Real.log sc.Y ≤ scaleMax := by linarith
  have hHundredLeAux : 100 ≤ scaleMax := by linarith
  have hExponentLeAux : (auxExponent : ℝ) ≤ scaleMax := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) auxExponent
    have h2 : (auxExponent : ℝ) ≤ 1 + auxExponent * (Θ - 1) := by
      have h0 : (0 : ℝ) ≤ auxExponent := Nat.cast_nonneg _
      have h4 : (auxExponent : ℝ) * 1 ≤ auxExponent * (Θ - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have h3 : (1 + (Θ - 1)) ^ auxExponent = Θ ^ auxExponent := by ring_nf
    linarith [hThetaPowLeAux auxExponent (by omega)]
  have hKlEq : kl = ⌈Real.log ε⁻¹ / g.η⌉₊ := by
    rw [hEpsInvEq, Real.log_pow]
  have hCardUnitLeT : (Fintype.card Unit : ℝ) ≤ sc.T := by simpa using hOneLeT
  have hRhoLeAux : ∀ v, (ρ v : ℝ) ≤ scaleMax := by
    intro v; cases v
    · show (k : ℝ) ≤ scaleMax
      have : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      linarith
    · show ((0 : ℕ) : ℝ) ≤ scaleMax
      simp; linarith
  have hmLeTheta : (m : ℝ) ≤ Θ := by linarith
  obtain ⟨hqPrimeLe, hQ, hLogLt, hLogNOneLe, hQSpec7, hQExtra⟩ :=
    ModuliSizeBounds.moduli_size_consequences hScaleOk hTwoThousandLeC hOneLeTheta (show m ≤ r by omega) hq' hq hLogQLe12
  obtain ⟨hValidDerived, hGrowthDerived, hScaleDerived⟩ := ScaleConsequences2.wide_scale_params_mono hAuxDepthLeC hBalance hScaleOk hValid hBetaTPowLeG hGPowLeLambda
  obtain ⟨hVarpiLower, hVarpiLe⟩ := ScaleConsequences2.varpi_between_T_and_G hBalance hScaleOk hϖ hR hRLe11
  have hScaleBound := ScaleConsequences2.T_le_exp_of_log_beta_mul_le hBalance hScaleOk hBetaT
  obtain ⟨hKappaAux6, hKappaSpec⟩ := ModulusGrowthBounds.modulus_lower_bounds (κ := κ) hSumLeC hΘ rfl hmLeTheta hKappaLe2 hScaleBound hN₁ hq'
  have hAuxPowLeT : scaleMax ^ auxDepth ≤ sc.T := by
    simp only [scaleMax]
    rcases max_choice (Real.log q) (Θ ^ (2 * C + 2 + auxExponent)) with h | h <;> rw [h]
    · exact hQExtra auxDepth hAuxDepthLeC
    · rw [← pow_mul]; exact (hThetaPowMono _ c hProductLeC).trans hThetaPowLeT
  have hMKAddFourLeThousandthRoot : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (m : ℝ) + k = r := by exact_mod_cast hkRange
    have h2 : Θ + 4 ≤ Θ ^ 2 := by
      have h4 : Θ * 100 ≤ Θ * Θ := mul_le_mul_of_nonneg_left hΘ hThetaPos.le
      rw [sq]; linarith
    have h3 := hThetaPowLeRoot 2 (by omega)
    linarith
  have hnm : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) = κ * (m + 1) := by simp
    rw [h1]; exact hKappaMLe.trans (hThetaPowLeRoot _ hThousandLeC)
  have hLogQLeAux : Real.log q ≤ scaleMax := le_max_left _ _
  have hR₁ : Fintype.card (Unit × Fin κ) * R ≤ κ * R := by simp
  haveI : Nonempty (Unit × Fin κ) := ⟨((), ⟨0, hOneLeKappa⟩)⟩
  have hcell : ∀ α : BlockIndex3.GroupedIndex Unit κ m, ∃ z : CellStableFamily w sc N₁ (BlockIndex3.tieredWeight g i₀ kl stepCount (α.1.2, α.2)),
      z.toStructuralData = (family9 ((), α.2)).toRationalApproximantFamily.toStructuralData ∧ PrimePowerApproximation.CellApproximationBounds z := fun α =>
    PrimePowerApproximation.exists_regular_of_approximant hScaleOk hLogNOneLe (family9 ((), α.2))
  choose ζ hζ using hcell
  have hTransfer := Full2.combineNodes_controlled_approx (w := w) hScaleOk (Φ := Unit × Fin κ) (m := m) (k := k) (q := q) (q' := q')
    (a := fun _ => bandIndicatorProfile2 g f) (fun _ => J.toBoundedStep) (fun _ => J.le_one) (fun _ => J) hMKAddFourLeThousandthRoot hnm hQ hLogLt hTauQPrimeLower hVarpiLower hVarpiLe
    (R' := R) (R₁ := κ * R) hR hR₁
  let Y : IntegralProjectivePoint → StructuralData w (BlockIndex3.GroupedIndex Unit κ m → ZMod q) := fun v =>
    GradedFlag.weightedStackFamily (Q := fun _ : BlockIndex3.GroupedIndex Unit κ m => q) (rootNodeWeight k v) fun _ => J
  have hCertSmul : ∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i))
      (GradedFlag.pushNodeFamily (fun _ : BlockIndex3.GroupedIndex Unit κ m => q') (nodeChoices i) (ρ (nodeChoices i) : ℝ≥0) (Y (nodeChoices i))))
      ((κ * R : ℕ) / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := by
    intro i
    rw [hρ]
    refine hTransfer.2 (nodeChoices i) ?_
    intro u hu
    fin_cases i <;> simp [nodeChoices] at hu <;> subst hu <;> norm_num
  have hEApplied := hE w sc g hBalance hValidDerived hGrowthDerived hScaleDerived he hScaleOk ε scaleMax m κ hε0 hEpsLeTenth hη rfl hm hmn hmLeAux hKappaLeAux hEpsInvLeAux
    hNLogYLeAux hHundredLeAux hExponentLeAux hAuxPowLeT ϖ i₀ kl stepCount hi₀ hIZeroBound hϖ rfl hKlEq Unit q q' Y ρ hCardUnitLeT hRhoLeAux hqPrimeLe hLogQLeAux hFrameCardLeAux
    (κ * R) (PrimePowerApproximation.lowDigitSum sc 5) hCertSmul N₁ hKappaSpec hKappaAux6 ζ (fun α => (hζ α).2)
  have hpc : (5 * m : ℝ≥0) + BlockIndex3.signedWeightSum (rootNodeWeight k) = ((5 * r - k : ℕ) : ℝ≥0) := by
    have h5 : 5 * r - k = 5 * m + 4 * k := by omega
    rw [h5]
    simp [BlockIndex3.signedWeightSum, Fin.sum_univ_three, nodeChoices, nodeWeight, rootNodeWeight]
  have hζ1 : ∀ α, (ζ α).toStructuralData = (family9 ((), α.2)).toRationalApproximantFamily.toStructuralData := fun α => (hζ α).1
  simp only [hρ, hζ1] at hEApplied
  have h1 := TransferCertificate.le_of_close_left hEApplied hTransfer.1
  rw [hpc] at h1
  have h2 := StackedBoxSums.approx_stack_unit_split (singleWeightNodeFamily m k J q' ϖ R) (fun β => (family9 β).toRationalApproximantFamily.toStructuralData) _ _ h1
  have h3 := Full2.le_of_stack_le_div_sqrt liftAdd _ _ hOneLeKappa h2
  refine TransferCertificate.le_mono_error2 h3 ?_
  exact ErrorBudgetBound.normalized_low_digit_error_le_neg_rpow (C := C) rfl hThreeEightLeC hΘ hThetaPowLeT rfl hmLeTheta hOneLeKappa

end ZetaTheory.Full2.ConeApproximationAssembly

end
