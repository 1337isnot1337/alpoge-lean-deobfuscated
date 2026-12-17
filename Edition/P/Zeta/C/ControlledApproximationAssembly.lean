/- Reading edition
Recasts the node weights 3 and 4 as natural numbers, distributes scaling over stacks,
bounds radius and low-digit terms, and proves the combined node family is close to a
reweighted truncated simplex stack with the stated error.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.S.ScaledFiltrationApproximation
public import P.Zeta.R.ReweightAlgebra
public import P.Zeta.F.FoldAndEncodingBoundedApproximation
public import P.Zeta.G.GradedFamilyTransferCertificates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.CoreAssembly2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertBounds

private def weightNat : IntegralProjectivePoint → ℕ
  | none => 4
  | some _ => 3

private theorem weight_eq_cast (v : IntegralProjectivePoint) : nodeWeight v = (weightNat v : ℝ≥0) := by
  cases v <;> simp [nodeWeight, weightNat]

private theorem node_weight_le_four (v : IntegralProjectivePoint) : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by
  cases v <;> norm_num [nodeWeight]

private theorem weightNat_le_four (v : IntegralProjectivePoint) : weightNat v ≤ 4 := by
  cases v <;> simp [weightNat]

private theorem signedWeightSum_cast (ρ : IntegralProjectivePoint → ℕ) :
    signedWeightSum (fun v => (ρ v : ℝ≥0)) = ((∑ i : Fin 3, weightNat (nodeChoices i) * ρ (nodeChoices i) : ℕ) : ℝ≥0) := by
  simp only [signedWeightSum, weight_eq_cast]
  push_cast
  rfl

private theorem smul_stack {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] (c : ℝ≥0) (F : ∀ α, StructuralData w (Γ α)) :
    StructuralData.smul c (StructuralData.stack F) = StructuralData.stack fun α => StructuralData.smul c (F α) := by
  apply ZetaTheory.BlockIndex3.ReweightAlgebra.gradedFamily_ext
  funext X
  show c • coneSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    coneSum Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold coneSum
  generalize (Finset.univ : Finset σ).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, MetricCone.smul_box, ih]

private theorem radius_inv_le {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} (hR : ScaleConditions2 c sc g) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) : 0 < (ϖ : ℝ) ∧ (ϖ : ℝ)⁻¹ ≤ 3 * (sc.T ^ 8)⁻¹ := by
  have hBetaInvLeTau : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hβ := g.betaPos
  have hη := g.etaPos
  have hOneLeExp : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have he0 := sc.tPowInvPos
  have hVarpiPos : 0 < (ϖ : ℝ) := by rw [hϖ]; positivity
  refine ⟨hVarpiPos, ?_⟩
  have hτ : sc.τ ≤ (sc.T ^ 8)⁻¹ := by
    have h1 := sc.tauBound2
    have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.power_bound hTPos.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (1 / sc.T / sc.T) ^ 4 = (sc.T ^ 8)⁻¹ := by field_simp
    linarith
  have hBetaInvLeTEight : g.β⁻¹ ≤ (sc.T ^ 8)⁻¹ := hBetaInvLeTau.trans hτ
  have hVarpiLower : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]; nlinarith
  have h5 : (ϖ : ℝ)⁻¹ ≤ (2 / 5 * g.β)⁻¹ := inv_anti₀ (by positivity) hVarpiLower
  have hInvEq : (2 / 5 * g.β)⁻¹ = 5 / 2 * g.β⁻¹ := by field_simp
  have h7 : (0 : ℝ) ≤ (sc.T ^ 8)⁻¹ := by positivity
  linarith

private theorem lowDigitSum_six_le_seven (sc : InfiniteDepthScaling) :
    0 ≤ PrimePowerApproximation.lowDigitSum sc 6 ∧ PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 7 ∧ sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  refine ⟨by unfold PrimePowerApproximation.lowDigitSum; positivity, ?_, ?_⟩
  · unfold PrimePowerApproximation.lowDigitSum
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
  · unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num

private theorem error_le_mul_sqrt {T Θ M Gc S ϖ δ' o o₁ lowerErr upperErr : ℝ} (hT : 100 ≤ T) (hThetaPos : 0 ≤ Θ) (hThetaLeT : Θ ≤ T)
    (hM : 1 ≤ M) (hGcLe : Gc ≤ M) (hGcNonneg : 0 ≤ Gc) (hGcLeT : Gc ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ 12 * Θ)
    (hϖ : 0 < ϖ) (hInvWeightBound : ϖ⁻¹ ≤ 3 * (T ^ 8)⁻¹) (hDeltaPrimeNonneg : 0 ≤ δ') (ho : 0 ≤ o) (ho₁ : o₁ = 8 * Θ * (T ^ 10)⁻¹)
    (hLowerErrNonneg : 0 ≤ lowerErr) (hConstPowLe : lowerErr ≤ upperErr) (hInvTLeUpperErr : T⁻¹ ≤ upperErr) :
    3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 / ϖ) +
        2 * (3 * ((2 * o₁ + 22 / ϖ) * Gc) + √(Gc * (3 * (10 * (1 + S) * o₁ + 100 * (1 + S) / ϖ) + lowerErr) ^ 2)) ≤
      100 * (δ' + o + upperErr) * √M := by
  have hTPos : 0 < T := by linarith
  have hTMulInv : T * T⁻¹ = 1 := mul_inv_cancel₀ hTPos.ne'
  set v := T⁻¹ with hWitness
  have hvPos : 0 < v := inv_pos.mpr hTPos
  have hv1 : v ≤ 1 / 100 := by
    rw [hWitness, inv_le_comm₀ hTPos (by norm_num)]
    norm_num
    linarith
  rw [← inv_pow] at hInvWeightBound ho₁
  rw [← hWitness] at hInvWeightBound ho₁
  set q := ϖ⁻¹ with hq
  have hqPos : 0 < q := inv_pos.mpr hϖ
  simp only [div_eq_mul_inv]
  rw [← hq]
  have hOOneNonneg : 0 ≤ o₁ := by
    rw [ho₁]
    exact mul_nonneg (mul_nonneg (by norm_num) hThetaPos) (pow_nonneg hvPos.le _)
  have hErrorLe5 : o₁ ≤ 8 * v ^ 9 := by
    rw [ho₁]
    have h1 : Θ * v ^ 10 ≤ T * v ^ 10 := mul_le_mul_of_nonneg_right hThetaLeT (pow_nonneg hvPos.le _)
    have h2 : T * v ^ 10 = v ^ 9 := by linear_combination v ^ 9 * hTMulInv
    have h3 : 8 * Θ * v ^ 10 = 8 * (Θ * v ^ 10) := by ring
    rw [h3]
    linarith
  have hGcO1Le : Gc * o₁ ≤ 8 * v ^ 8 := by
    have h1 : Gc * o₁ ≤ T * (8 * v ^ 9) := mul_le_mul hGcLeT hErrorLe5 hOOneNonneg (by linarith)
    have h2 : T * (8 * v ^ 9) = 8 * v ^ 8 := by linear_combination 8 * v ^ 8 * hTMulInv
    linarith
  have hGcQLe : Gc * q ≤ 3 * v ^ 7 := by
    have h1 : Gc * q ≤ T * (3 * v ^ 8) := mul_le_mul hGcLeT hInvWeightBound hqPos.le (by linarith)
    have h2 : T * (3 * v ^ 8) = 3 * v ^ 7 := by linear_combination 3 * v ^ 7 * hTMulInv
    linarith
  have hSLe : 1 + S ≤ 13 * T := by linarith
  have hSNonneg : 0 ≤ 1 + S := by linarith
  have hSo : (1 + S) * o₁ ≤ 104 * v ^ 8 := by
    have h1 : (1 + S) * o₁ ≤ (13 * T) * (8 * v ^ 9) := mul_le_mul hSLe hErrorLe5 hOOneNonneg (by linarith)
    have h2 : (13 * T) * (8 * v ^ 9) = 104 * v ^ 8 := by linear_combination 104 * v ^ 8 * hTMulInv
    linarith
  have hSQLe : (1 + S) * q ≤ 39 * v ^ 7 := by
    have h1 : (1 + S) * q ≤ (13 * T) * (3 * v ^ 8) := mul_le_mul hSLe hInvWeightBound hqPos.le (by linarith)
    have h2 : (13 * T) * (3 * v ^ 8) = 39 * v ^ 7 := by linear_combination 39 * v ^ 7 * hTMulInv
    linarith
  have hvEightLeSeven : v ^ 8 ≤ v ^ 7 := pow_le_pow_of_le_one hvPos.le (by linarith) (by norm_num)
  have hvSevenNonneg : 0 ≤ v ^ 7 := pow_nonneg hvPos.le _
  set X := 3 * (10 * (1 + S) * o₁ + 100 * (1 + S) * q) + lowerErr with hX
  have hXe : X = 30 * ((1 + S) * o₁) + 300 * ((1 + S) * q) + lowerErr := by rw [hX]; ring
  have hXNonneg : 0 ≤ X := by
    rw [hXe]
    have := mul_nonneg hSNonneg hOOneNonneg
    have := mul_nonneg hSNonneg hqPos.le
    linarith
  have hXLe : X ≤ 15000 * v ^ 7 + upperErr := by
    rw [hXe]
    linarith
  have hsG : √(Gc * X ^ 2) = √Gc * X := by
    rw [Real.sqrt_mul hGcNonneg, Real.sqrt_sq hXNonneg]
  rw [hsG]
  have hSqrtM : 1 ≤ √M := Real.one_le_sqrt.mpr hM
  have hSqrtGcLe : √Gc ≤ √M := Real.sqrt_le_sqrt hGcLe
  have hSqrtXLe : √Gc * X ≤ √M * (15000 * v ^ 7 + upperErr) :=
    mul_le_mul hSqrtGcLe hXLe hXNonneg (by linarith)
  have k1' : √Gc * X ≤ 15000 * (v ^ 7 * √M) + upperErr * √M := by
    have : √M * (15000 * v ^ 7 + upperErr) = 15000 * (v ^ 7 * √M) + upperErr * √M := by ring
    linarith
  have hvPowSixLe : v ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ hvPos.le hv1 6
  have hvPowSevenLe : 32000 * v ^ 7 ≤ v := by
    have e1 : 32000 * v ^ 7 = v * (32000 * v ^ 6) := by ring
    have e2 : 32000 * v ^ 6 ≤ 1 := by norm_num at hvPowSixLe ⊢; linarith
    rw [e1]
    calc v * (32000 * v ^ 6) ≤ v * 1 := mul_le_mul_of_nonneg_left e2 hvPos.le
      _ = v := mul_one v
  have hSqrtMNonneg : 0 ≤ √M := by linarith
  have hOLeMul : o ≤ o * √M := le_mul_of_one_le_right ho hSqrtM
  have hvSevenLeMul : v ^ 7 ≤ v ^ 7 * √M := le_mul_of_one_le_right hvSevenNonneg hSqrtM
  have hScaledSevenLe : 32000 * (v ^ 7 * √M) ≤ upperErr * √M := by
    have : 32000 * (v ^ 7 * √M) = (32000 * v ^ 7) * √M := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hvPowSevenLe.trans hInvTLeUpperErr) hSqrtMNonneg
  have hDeltaSqrtNonneg : 0 ≤ δ' * √M := mul_nonneg hDeltaPrimeNonneg hSqrtMNonneg
  have hSevenSqrtNonneg : 0 ≤ upperErr * √M := mul_nonneg (le_trans hvPos.le hInvTLeUpperErr) hSqrtMNonneg
  have hoSqrtNonneg : 0 ≤ o * √M := mul_nonneg ho hSqrtMNonneg
  have eL : 3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 * q) +
      2 * (3 * ((2 * o₁ + 22 * q) * Gc) + √Gc * X) =
      12 * (δ' * √M) + 60 * o + 72 * (Gc * o₁) + 300 * q + 132 * (Gc * q) + 2 * (√Gc * X) := by ring
  have hDistrib : 100 * (δ' + o + upperErr) * √M = 100 * (δ' * √M) + 100 * (o * √M) + 100 * (upperErr * √M) := by ring
  rw [eL, hDistrib]
  linarith

theorem controlled_approx_of_wide_scale : ∀ c₀ ce : ℕ, ∃ C₁ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 1 ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T →
    (sc.T ^ ce)⁻¹ ≤ sc.e →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → PrimePowerApproximation.isAdmissible2 sc →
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
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : GroupedIndex G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : IntegralProjectivePoint → StructuralData w (∀ α, ZMod (q α))) (ρ : IntegralProjectivePoint → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, TransferCertificate.AsympMonotone (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (liftResidues 𝓔 N) (x v)
      (StructuralData.stack fun _ : G => TransferCertificate.reweight (ρ v : ℝ≥0) id (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (δ' * √(Fintype.card (GroupedIndex G κ m)))) →
      Le (liftResidues 𝓔 N) (combineNodes ϖ Rx x)
        (StructuralData.stack fun _ : G => TransferCertificate.reweight ((5 * m : ℝ≥0) + signedWeightSum fun v => (ρ v : ℝ≥0)) id (truncatedSimplexFamily (w := w) 𝓔 N ϖ R))
        (C₁ * (δ' + o + PrimePowerApproximation.lowDigitSum sc 7) * √(Fintype.card (GroupedIndex G κ m))) := by
  intro c₀ ce
  refine ⟨100, ?_⟩
  intro C c hEightLeMax hc w sc g hScaleConditions hGridParams hce hBetaTPowLeG hGPowLeLambda hScaleOk ε Θ m κ hε hLeOne hη hκ hm hmn hmLeTheta hKappaLe hInvEpsLe hY hΘ hThetaLowerAux
    hThetaLeT ϖ i₀ kl logTwoSteps hKlLeI0 hI0AddLogTwoLeK hϖ hKTwoLt hKlEqCeil N _ hN hLogNLeTheta 𝓔 hMatrixDef hinj hAbsBound R hR1 hRLeVarpiT hControlledApprox hLiftComparison G _ _ _ q _ x ρ
    δ' S Λ e hG hS hΛ hρ hq hx Rx o hxR hle
  set M : ℕ := Fintype.card (GroupedIndex G κ m) with hMDef
  obtain ⟨hVarpiPos, hVarpiInvBound⟩ := radius_inv_le hScaleConditions hϖ
  have ht : (0 : ℝ≥0) < ϖ := by exact_mod_cast hVarpiPos
  have hCertValid : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by decide, fun v => by simp⟩
  have hk : 0 < 3 := by norm_num
  have hVarpiThetaLe : (ϖ : ℝ) * Θ ^ 8 ≤ R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hEightLeMax) hVarpiPos.le).trans hR1
  obtain ⟨auxData, hAuxSpec, hIP⟩ := transfer_cert_scaled_family (w := w) (sc := sc) hc (by omega) hε hLeOne hκ hm hmLeTheta hKappaLe hΘ hThetaLowerAux hThetaLeT hN hLogNLeTheta
    hinj hAbsBound hVarpiPos hVarpiThetaLe
  set o₁ : ℝ := 8 * Θ * (sc.T ^ 10)⁻¹ with ho₁
  set z : Fin 3 → StructuralData w (weightedSimplex 𝓔 N) := fun i =>
    TransferCertificate.reweight ((weightNat (nodeChoices i) * ρ (nodeChoices i) : ℕ) : ℝ≥0) id
      (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N))) with hz
  have hSmulFamily : ∀ i : Fin 3, StructuralData.smul (nodeWeight (nodeChoices i))
      (StructuralData.stack fun _ : G => TransferCertificate.reweight (ρ (nodeChoices i) : ℝ≥0) id (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N))) =
      StructuralData.stack fun _ : G => z i := by
    intro i
    have hc' : nodeWeight (nodeChoices i) * (ρ (nodeChoices i) : ℝ≥0) = ((weightNat (nodeChoices i) * ρ (nodeChoices i) : ℕ) : ℝ≥0) := by
      rw [weight_eq_cast]; push_cast; ring
    rw [smul_stack]
    congr 1
    funext _
    rw [ZetaTheory.BlockIndex3.ReweightAlgebra.smul_reweight, hc']
  have hProdLeFourTheta : ∀ i : Fin 3, ((weightNat (nodeChoices i) * ρ (nodeChoices i) : ℕ) : ℝ) ≤ 4 * Θ := by
    intro i
    push_cast
    exact mul_le_mul (by exact_mod_cast weightNat_le_four _) (hρ _) (by positivity) (by norm_num)
  have hzI : ∀ i, TransferCertificate.HasUniformBoundedApproximation (z i) (R / ϖ) o₁ := fun i => hAuxSpec _ _ (hProdLeFourTheta i)
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hThetaPos : (0 : ℝ) ≤ Θ := by linarith
  have hOOneNonneg : 0 ≤ o₁ := mul_nonneg (mul_nonneg (by norm_num) hThetaPos) (inv_nonneg.mpr (pow_nonneg hTPos.le _))
  have hKappaPos : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hMPos : 0 < M := Fintype.card_pos_iff.mpr ⟨((Classical.arbitrary G, ⟨0, hKappaPos⟩), 0)⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMPos
  have hSqrtM : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have : Nonempty 𝓔 := hMatrixDef.to_subtype
  obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy ((∀ α, ZMod (q α)) × (G → weightedSimplex 𝓔 N)) ∅
  have hDeltaNonneg : 0 ≤ δ' := by
    have h := dist_nonneg.trans ((hle none).2 (fun ω => (E ω).1) (fun ω => (E ω).2) hE)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hSqrtM
    linarith
  have hONonneg : 0 ≤ o := by
    have hNondeg : Uniform2 (pair2 (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    obtain ⟨u, -, hd⟩ := hxR none (fun ω => (E ω).1) (nondegenerate_pair_iff.mp hNondeg).1
    exact dist_nonneg.trans hd
  have hyI : ∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.stack fun _ : G => z i) (((Fintype.card G * R : ℕ) : ℝ) / ϖ)
      (Fintype.card G * o₁) := by
    intro i
    refine filteredShifted_mono_radius (transfer_cert_stack fun _ => hzI i) (le_of_eq ?_) le_rfl
    push_cast
    ring
  have hA : ∀ i : Fin 3, Le (liftResidues 𝓔 N) (StructuralData.smul (nodeWeight (nodeChoices i)) (x (nodeChoices i)))
      (StructuralData.stack fun _ : G => z i) (4 * (δ' * √(M : ℝ))) := by
    intro i
    rw [← hSmulFamily i]
    exact TransferCertificate.le_mono_error2 (TransferCertificate.le_smul (hle _) _)
      (mul_le_mul_of_nonneg_right (node_weight_le_four _) (mul_nonneg hDeltaNonneg hSqrtM.le))
  have hGcNonneg : (0 : ℝ) ≤ Fintype.card G * o₁ := mul_nonneg (Nat.cast_nonneg _) hOOneNonneg
  have hTransfer := TransferCertificate.saturated_le_of_le three_injective hCertValid hk ht (R := Rx) (R' := Fintype.card G * R)
    (ξ := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (x (nodeChoices i))) (y := fun i => StructuralData.stack fun _ : G => z i)
    (o := o + Fintype.card G * o₁) hA
    (fun i => filteredShifted_mono_radius (hxR _) le_rfl (by linarith)) (fun i => filteredShifted_mono_radius (hyI i) le_rfl (by linarith))
  have hD := TransferCertificate.le_smul hTransfer 3
  have hTransferBack := TransferCertificate.averaged_stack_close three_injective hCertValid hk ht (σ := G) (R := Fintype.card G * R) (R' := R) le_rfl
    (fun i (_ : G) => z i) (o := o₁) (fun i _ => hzI i)
  have hApproxSmul := TransferCertificate.ControlledApprox.smul 3 hTransferBack
  rw [smul_stack] at hApproxSmul
  have hScaledEstimate := ZetaTheory.GradedFlag.scaled_gradedFamily_estimate three_injective hCertValid hk ht (R := R) (R₀ := R)
    (fun i => weightNat (nodeChoices i) * ρ (nodeChoices i))
    (fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N)))
    (o := o₁) (fun i => auxData _) (fun i => hAuxSpec _ _ (hProdLeFourTheta i)) hIP
  have hApproxSmulAux := TransferCertificate.ControlledApprox.smul 3 hScaledEstimate
  rw [ZetaTheory.BlockIndex3.ReweightAlgebra.smul_reweight] at hApproxSmulAux
  have h3 : (3 : ℝ≥0) * (((∑ v : Fin 3, weightNat (nodeChoices v) * ρ (nodeChoices v) : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) =
      signedWeightSum fun v => (ρ v : ℝ≥0) := by
    rw [signedWeightSum_cast]
    push_cast
    field_simp
  rw [h3] at hApproxSmulAux
  have hApproxMap := TransferCertificate.ControlledApprox.reweight (signedWeightSum fun v => (ρ v : ℝ≥0)) id hControlledApprox
  rw [ZetaTheory.BlockIndex3.ReweightAlgebra.reweight_reweight] at hApproxMap
  have E2 := ZetaTheory.BlockIndex3.ReweightAlgebra.controlled_trans hApproxSmulAux hApproxMap
  have hApproxSum := TransferCertificate.ControlledApprox.stack (σ := G) (fun _ : G => E2)
  have E := ZetaTheory.BlockIndex3.ReweightAlgebra.controlled_trans hApproxSmul hApproxSum
  have hF := TransferCertificate.le_of_close_right hD E
  refine TransferCertificate.le_mono_error2 hF ?_
  obtain ⟨hLowerErrNonneg, hConstPowLe, hInvTLeUpperErr⟩ := lowDigitSum_six_le_seven sc
  have hThetaLeT2 : Θ ≤ sc.T := (le_self_pow₀ (by linarith) (by omega)).trans hThetaLeT
  have hGcLe : (Fintype.card G : ℝ) ≤ M := by
    have : Fintype.card G ≤ M := by
      rw [hMDef, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hKappaPos (Nat.succ_pos m))
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ v : Fin 3, ((weightNat (nodeChoices v) * ρ (nodeChoices v) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : ∑ v : Fin 3, ((weightNat (nodeChoices v) * ρ (nodeChoices v) : ℕ) : ℝ) ≤ 12 * Θ := by
    rw [Fin.sum_univ_three]
    linarith [hProdLeFourTheta 0, hProdLeFourTheta 1, hProdLeFourTheta 2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
  exact error_le_mul_sqrt sc.hundred_le_T hThetaPos hThetaLeT2 hM1 hGcLe (Nat.cast_nonneg _) hG hS0 hS hVarpiPos hVarpiInvBound hDeltaNonneg hONonneg rfl hLowerErrNonneg hConstPowLe hInvTLeUpperErr

end CoreAssembly2

end ZetaTheory.BlockIndex3
