/- Reading edition
Provides elementary power inequalities for large parameters and combines them with the
main approximation hypothesis to derive a uniform family transfer bound with explicit
constants.
-/

module
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.G.GroupedResidueLift
public import P.Zeta.I.IntermediateModulusExistence
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.BlockIndex3
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem pow_le_rpow_inv_of_pow_le2 {Θ T : ℝ} (hΘ : 1 ≤ Θ) {c k n : ℕ} (hn : 0 < n) (hk : k * n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ^ k ≤ T ^ (1 / (n : ℝ)) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  have h1 : Θ ^ k = ((Θ ^ k) ^ n) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (Θ ^ k) n, ← Real.rpow_mul h0, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hΘ hk).trans h

theorem power_ineqs_of_hundred_le {Θ : ℝ} (h : 100 ≤ Θ) :
    2 * Θ ≤ Θ ^ 2 ∧ Θ * (2 * Θ) ≤ Θ ^ 3 ∧ 2 * (Θ + Θ) ≤ Θ ^ 2 ∧ Θ * Θ ≤ Θ ^ 3 := by
  have h1 := mul_nonneg (sq_nonneg Θ) (sub_nonneg.2 h)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg Θ], by nlinarith, by nlinarith [sq_nonneg Θ]⟩

theorem main_approximation_assembly (hTS : MainApproximation) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ), kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → logTwoSteps = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q q' : ℕ) [NeZero q] [NeZero q']
      (Y : IntegralProjectivePoint → StructuralData w (GroupedIndex G κ m → ZMod q)) (ρ : IntegralProjectivePoint → ℕ),
      (Fintype.card G : ℝ) ≤ sc.T → (∀ v, (ρ v : ℝ) ≤ Θ) → (q' : ℝ) ≤ q → Real.log q ≤ Θ →
      (Fintype.card (GroupedIndex G κ m) : ℝ) ≤ Θ →
    ∀ (Rx : ℕ) (o : ℝ),
      (∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i))
        (GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') (nodeChoices i) (ρ (nodeChoices i) : ℝ≥0) (Y (nodeChoices i)))) (Rx / ϖ) o) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
      ((C : ℝ) / ε) ^ (2 * m) * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : GroupedIndex G κ m, CellStableFamily w sc N₁ (tieredWeight g i₀ kl logTwoSteps (α.1.2, α.2)), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le (liftAdd (q := fun _ => N₁)) (combineNodes ϖ Rx fun v => GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v))
        (TransferCertificate.add (StructuralData.scaledPartitionFamily (5 * m + signedWeightSum fun v => (ρ v : ℝ≥0)))
          (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)))
        (C₀ * (C * m ^ 3 * √ε + PrimePowerApproximation.lowDigitSum sc 5 + o + PrimePowerApproximation.lowDigitSum sc 7) * √(Fintype.card (GroupedIndex G κ m))) := by
  classical
  obtain ⟨c₀, hcZeroSpec⟩ := hTS
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨baseConst, degreeA, degreeB, hT⟩ := hcZeroSpec ce hce
  obtain ⟨scaleFactor, hExponentSpec, cN, hN⟩ := DefectVanishesOn.BandUpperComparison.exists_intermediate_modulus degreeA degreeB
  refine ⟨baseConst, max degreeA ⌈scaleFactor⌉₊, degreeB + cN + degreeA + 3000, ?_⟩
  intro w sc g hBalance hValid hBetaMem hGPowLeLambda he hScaleOk ε Θ m κ hε0 hLeOne hη hκ hm1 hmn hmLeTheta hKappaLe2 hInvEpsLe hScaleBound hHundredLeTheta hThetaLowerAux hThetaLeT ϖ i₀ kl logTwoSteps
    hkLeLam hi₀ hϖ hKTwoLower hKlEqCeil G _ _ _ q q' _ _ Y ρ hGcLeT hRhoAux11 hqPrimeLe hLogQLe12 hCardLe53 Rx o hzApprox N₁ _ hNOneMulLeQPrime hQPrimeBound3 ζ hζ
  set C : ℕ := max degreeA ⌈scaleFactor⌉₊ with hTensorRewrite
  set c : ℕ := degreeB + cN + degreeA + 3000 with hcEq
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hDegLeC : (degreeA : ℝ) ≤ C := by exact_mod_cast le_max_left _ _
  have hConstLeC2 : scaleFactor ≤ (C : ℝ) := (Nat.le_ceil scaleFactor).trans (by exact_mod_cast le_max_right _ _)
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hValid.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hOneLeG : (1 : ℝ) ≤ sc.G := (one_le_pow₀ hOneLeBetaMulT).trans hBetaMem
  have hPropAtT : GridParameters degreeB sc g sc.T := ZeroEstimates.GridParameters.antitone_exponent2 hValid hOneLeT (by omega)
  have hBetaTPowLeG : (g.β * sc.T) ^ degreeB ≤ sc.G := (pow_le_pow_right₀ hOneLeBetaMulT (by omega)).trans hBetaMem
  have hGPowLeLambda5 : sc.G ^ degreeB ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG (by omega)).trans hGPowLeLambda
  have hThetaPowLeT : Θ ^ degreeB ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaLeT
  have hOneLeKappa : 1 ≤ κ := by
    rw [hκ]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (by positivity))
  have hOneLeN : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hcast : ((κ * m : ℕ) : ℝ) ^ (2 * (C : ℝ)) = ((κ : ℝ) * m) ^ (2 * C) := by
    rw [show (2 * (C : ℝ)) = ((2 * C : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  obtain ⟨N, hN1, hNLe, hNSize, hNB, hNProp, hNConclusion⟩ := hN (C : ℝ) hConstLeC2 c (by omega) sc.T ε κ m N₁ q' hHundredLeT hε0 hLeOne
    hm1 hOneLeKappa hOneLeN (by rw [hcast]; exact_mod_cast hNOneMulLeQPrime) (by exact_mod_cast hQPrimeBound3)
  haveI : NeZero N := ⟨by omega⟩
  have hLogNLeTheta : Real.log N ≤ Θ := by
    have hNPos : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log hNPos (hNLe.trans hqPrimeLe)).trans hLogQLe12
  obtain ⟨𝓔, -, hinj, hEBound, hESpec⟩ := hT w sc g hBalance hPropAtT hBetaTPowLeG hGPowLeLambda5 he hScaleOk ε Θ m κ hε0 hLeOne hη hκ hm1 hmn hmLeTheta
    hKappaLe2 hInvEpsLe hScaleBound hHundredLeTheta (hDegLeC.trans hThetaLowerAux) hThetaPowLeT ϖ i₀ kl logTwoSteps hkLeLam hi₀ hϖ hKTwoLower hKlEqCeil N hNSize hLogNLeTheta
  have hOneLeExp : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos.le; positivity)
  have hVarpiLower : (2 / 5 : ℝ) ≤ ϖ := by
    have : (1 : ℝ) ≤ g.β * Real.exp (i₀ * g.η) := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeExp
    rw [hϖ]
    linarith
  have hThetaPowHundredLeT : Θ ^ degreeA * 100 ≤ sc.T := by
    have h1 : Θ ^ degreeA * Θ ≤ sc.T := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaLeT
    have h2 : (0 : ℝ) ≤ Θ ^ degreeA := by positivity
    exact (mul_le_mul_of_nonneg_left hHundredLeTheta h2).trans h1
  have hVarpiNonneg : (0 : ℝ) ≤ ϖ := ϖ.2
  have hFortyLeVarpiT : 40 ≤ (ϖ : ℝ) * sc.T := by linarith [mul_le_mul hVarpiLower hHundredLeT (by norm_num) hVarpiNonneg]
  have hR1 : (ϖ : ℝ) * Θ ^ degreeA ≤ (⌈(ϖ : ℝ) * Θ ^ degreeA⌉₊ : ℕ) := Nat.le_ceil _
  have hCeilLe : ((⌈(ϖ : ℝ) * Θ ^ degreeA⌉₊ : ℕ) : ℝ) ≤ ϖ * sc.T := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * Θ ^ degreeA by positivity)
    have h3 : (ϖ : ℝ) * (Θ ^ degreeA * 100) ≤ ϖ * sc.T := mul_le_mul_of_nonneg_left hThetaPowHundredLeT hVarpiNonneg
    linarith [h1, h3, hFortyLeVarpiT]
  obtain ⟨-, -, -, hRBound⟩ := hESpec _ hR1 hCeilLe
  have hM1 : (1 : ℝ) ≤ √(Fintype.card (GroupedIndex G κ m) : ℝ) := by
    haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have hWeightNonneg : (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hThetaCubeLe : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := pow_le_rpow_inv_of_pow_le2 hOneLeTheta (k := 3) (n := 1000) (by norm_num) (by omega) hThetaLeT
    convert this using 2 <;> norm_num
  have hThetaSqLe : Θ ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have := pow_le_rpow_inv_of_pow_le2 hOneLeTheta (k := 2) (n := 100) (by norm_num) (by omega) hThetaLeT
    convert this using 2 <;> norm_num
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaLeT
  obtain ⟨hThetaSqBound, hThetaCube2, hThetaPowBound, hThetaLogBound⟩ := power_ineqs_of_hundred_le hHundredLeTheta
  have hM : (Fintype.card (GroupedIndex G κ m) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ((mul_le_mul_of_nonneg_right hCardLe53 (by linarith)).trans hThetaCube2).trans hThetaCubeLe
  have hr : ∀ v, (m : ℝ) + (ρ v : ℝ) ≤ sc.T := fun v => by linarith [hRhoAux11 v]
  have hS : Real.log (∏ _α : GroupedIndex G κ m, (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ hThetaCubeLe
    have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have h1 : (Fintype.card (GroupedIndex G κ m) : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul hCardLe53 hLogQLe12 hLogQNonneg (by linarith)
    linarith
  have hΛ : 2 * (Θ + Θ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith
  have hPointProp : ∀ v, TransferCertificate.AsympMonotone (GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Real.log (∏ _α : GroupedIndex G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    refine TransferCertificate.asympMonotone_mono (GradedFlag.asympMonotone_pushed (q' := fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v) le_rfl) ?_ le_rfl
    push_cast
    linarith [hRhoAux11 v]
  have hle : ∀ v, Le (liftResidues 𝓔 N) (GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (StructuralData.stack fun _ : G => TransferCertificate.reweight (ρ v : ℝ≥0) id (filterFamily (w := w) m v (gridLiftInt 𝓔 N)))
      (PrimePowerApproximation.lowDigitSum sc 5 * √(Fintype.card (GroupedIndex G κ m) : ℝ)) := fun v =>
    TransferCertificate.le_mono_error2 (GroupedResidueLift.liftResidues_le hScaleOk v 𝓔 N _ Θ hinj hEBound hNB hqPrimeLe hLogQLe12 hHundredLeTheta (ρ v)
      (hRhoAux11 v) (hr v) hM (Y v)) (le_mul_of_one_le_right hWeightNonneg hM1)
  have hRadiusNonneg : (0 : ℝ) ≤ 2 * (Θ + Θ) := by linarith
  let inTriple : IntegralProjectivePoint → Prop := fun v => ∃ i : Fin 3, nodeChoices i = v
  let x : IntegralProjectivePoint → StructuralData w (∀ _ : GroupedIndex G κ m, ZMod q') := fun v =>
    if inTriple v then GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v) else TransferCertificate.topPath
  have hxB : ∀ i : Fin 3, x (nodeChoices i) =
      GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') (nodeChoices i) (ρ (nodeChoices i) : ℝ≥0) (Y (nodeChoices i)) :=
    fun i => if_pos ⟨i, rfl⟩
  have hXProp : ∀ v, TransferCertificate.AsympMonotone (x v) (Real.log (∏ _α : GroupedIndex G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    by_cases hWitness : inTriple v
    · have hxv : x v = GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos hWitness
      rw [hxv]
      exact hPointProp v
    · have hxv : x v = TransferCertificate.topPath := if_neg hWitness
      rw [hxv]
      intro X X' _ _ τ _ _ _
      simp only [TransferCertificate.topPath, dist_self, zero_add]
      exact mul_nonneg hRadiusNonneg (by unfold hKBound6; positivity)
  have hle' : ∀ v, Le (liftResidues 𝓔 N) (x v)
      (StructuralData.stack fun _ : G => TransferCertificate.reweight (ρ v : ℝ≥0) id (filterFamily (w := w) m v (gridLiftInt 𝓔 N)))
      (PrimePowerApproximation.lowDigitSum sc 5 * √(Fintype.card (GroupedIndex G κ m) : ℝ)) := by
    intro v
    by_cases hWitness : inTriple v
    · have hxv : x v = GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos hWitness
      rw [hxv]
      exact hle v
    · have hxv : x v = TransferCertificate.topPath := if_neg hWitness
      rw [hxv]
      refine ⟨(hle v).1, fun A X _ => ?_⟩
      simp only [TransferCertificate.topPath, dist_self]
      exact mul_nonneg hWeightNonneg (Real.sqrt_nonneg _)
  have hScaledFamilyBound : ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (x v)) (Rx / ϖ) o := by
    intro v
    by_cases hWitness : inTriple v
    · obtain ⟨i, rfl⟩ := hWitness
      rw [hxB i]
      exact hzApprox i
    · have hxv : x v = TransferCertificate.topPath := if_neg hWitness
      rw [hxv]
      intro X hX
      obtain ⟨u, -, hu⟩ := hzApprox 0 X hX
      refine ⟨0, AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.isBoundedBy_zero (by positivity), ?_⟩
      have h0 : (StructuralData.smul (nodeWeight v) (TransferCertificate.topPath : StructuralData w (∀ _ : GroupedIndex G κ m, ZMod q'))).Y X = 0 := by
        simp [StructuralData.smul, TransferCertificate.topPath]
      rw [h0, dist_self]
      exact dist_nonneg.trans hu
  have hx := hRBound G (fun _ => q') x ρ (PrimePowerApproximation.lowDigitSum sc 5) (Real.log (∏ _α : GroupedIndex G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0
    hGcLeT hS hΛ hRhoAux11 (fun _ => hNB) hXProp Rx o hScaledFamilyBound hle' N₁ hNProp hNConclusion ζ hζ
  have hXEq : combineNodes ϖ Rx x = combineNodes ϖ Rx fun v => GradedFlag.pushNodeFamily (fun _ : GroupedIndex G κ m => q') v (ρ v : ℝ≥0) (Y v) := by
    unfold combineNodes
    simp only [hxB]
  rw [hXEq] at hx
  refine TransferCertificate.le_mono_error2 hx ?_
  have h1 : (degreeA : ℝ) * m ^ 3 * √ε ≤ (C : ℝ) * m ^ 3 * √ε := by gcongr
  have hSqrtNonneg : (0 : ℝ) ≤ √(Fintype.card (GroupedIndex G κ m) : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hSqrtNonneg

end ZetaTheory.BlockIndex3
