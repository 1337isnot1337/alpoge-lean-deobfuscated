/- Reading edition
Proves energy_increment_le, an elementary inequality bounding ((Real.sqrt G + ((δ₁ + ce) *
Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * scaledRoot) / M by 30 * n * (δ + δ₁ + η)
under 0 ≤ G ≤ M * n, 1 ≤ M, 1 ≤ n, scaledRoot = Real.sqrt n, 0 ≤ δ, 0 ≤ δ₁ ≤ 1, 0 ≤ ce ≤ η ≤ 1,
0 ≤ e₀, 0 ≤ L, and e₀ + L ≤ η. It then proves exists_expansion_refined. Assuming
BandApproximantExists, that theorem produces threshold, C₀, and C with 1 ≤ C such that for every
ce ≥ threshold there is c with the following property. For all B, x, bound, Θ, w, sc, h, η, σ, P,
m, e, e₃, e'', U, R, D, o, δ, δ₁, Λ, e₀, and v : StructuralData w (Box fun _ : σ => 2 ^ e)
satisfying 1 ≤ x, admissibleDefect ce c C₀ B x bound Θ sc h η (Fintype.card σ),
sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U ≤ sc.T ^ (1 / 1000 : ℝ) / 2, 0 ≤ R ≤ Θ, 0 ≤ D ≤ h * Θ,
0 ≤ o ≤ sc.T ^ (-(1 / 2 : ℝ)), m ≤ sc.n, (e : ℝ) * Real.log 2 ≤ bound, 0 ≤ δ ≤ 1, 0 ≤ δ₁ ≤ 1,
(P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η) for all α, HasUniformPathApproximation
v R D o, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) v
(3 * sc.n * Real.log sc.Y) U δ, the cell-stack bound Le liftAdd v (StructuralData.stack
fun α => (ζ α).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ)) for every ζ with
PrimePowerApproximation.CellApproximationBounds (ζ α) for all α, 0 ≤ Λ ≤ Θ,
0 ≤ e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)), AsympMonotone v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀, e₃ + sc.n ≤ e,
e'' + sc.n ≤ e₃, and 5 * sc.n ≤ e'', the conclusion is Nonempty (HasLocalProductExpansion w sc h
η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
(Real.sqrt (30 * sc.n * (δ + δ₁ + η)))). Warning: the field names step.names and step.hSymm do
not describe the bounds they supply in this proof.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.Z.ZetaStackComparisons
public import P.Zeta.R.RestrictedTransferErrorBound
public import P.Zeta.U.UnselectedFactorWittBound
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.ZeroEstimates.G.GramLowerBoundForApproximateAddition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem energy_increment_le {G M n δ δ₁ ce η e₀ L scaledRoot : ℝ} (hGNonneg : 0 ≤ G) (hGUpper2 : G ≤ M * n) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hScaledRootEqSqrtN : scaledRoot = Real.sqrt n) (hδ : 0 ≤ δ) (hDeltaOneNonneg : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1) (hProductSign : 0 ≤ ce) (hce : ce ≤ η)
    (hη : η ≤ 1) (he0 : 0 ≤ e₀) (hL : 0 ≤ L) (hb : e₀ + L ≤ η) :
    ((Real.sqrt G + ((δ₁ + ce) * Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * scaledRoot) / M ≤
      30 * n * (δ + δ₁ + η) := by
  subst hScaledRootEqSqrtN
  have hr : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have hp : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hM' : M = Real.sqrt M ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hn' : n = Real.sqrt n ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hG' : G = Real.sqrt G ^ 2 := (Real.sq_sqrt hGNonneg).symm
  have hg0 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hg : Real.sqrt G ≤ Real.sqrt M * Real.sqrt n := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hGUpper2
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < M)]
  generalize Real.sqrt G = g at hg0 hg hG' ⊢
  generalize Real.sqrt M = r at hr hM' hg ⊢
  generalize Real.sqrt n = p at hp hn' hg ⊢
  subst hM' hn' hG'
  have hu0 : 0 ≤ δ₁ + ce := by linarith
  have hu2 : δ₁ + ce ≤ 2 := by linarith
  have hEZeroAddLNonneg : 0 ≤ e₀ + L := by linarith
  have hOneLeRSqPSq : 1 ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hr hp zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have hpp : p ≤ p ^ 2 := by nlinarith
  have hRLeRSq : r ≤ r ^ 2 := by nlinarith
  have hRSqLeRSqPSq : r ^ 2 ≤ r ^ 2 * p ^ 2 := by nlinarith
  have hrp : r * p ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hRLeRSq hpp (by linarith) (by nlinarith)]
  have hRSqPLeRSqPSq : r ^ 2 * p ≤ r ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
  have h1 : g * ((δ₁ + ce) * r + e₀ + L) ≤ r * p * ((δ₁ + ce) * r + e₀ + L) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h2 : ((δ₁ + ce) * r + e₀ + L) ^ 2 ≤ 2 * ((δ₁ + ce) * r) ^ 2 + 2 * (e₀ + L) ^ 2 := by
    nlinarith [sq_nonneg ((δ₁ + ce) * r - (e₀ + L))]
  have h4 : ((δ₁ + ce) * r) ^ 2 ≤ 2 * (δ₁ + ce) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ (δ₁ + ce) * r ^ 2)
    nlinarith
  have h5 : (e₀ + L) ^ 2 ≤ e₀ + L := by nlinarith
  have hDeltaOneCeRSqPLe : (δ₁ + ce) * (r ^ 2 * p) ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hRSqPLeRSqPSq hu0
  have hEZeroLRPLe : (e₀ + L) * (r * p) ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hrp hEZeroAddLNonneg
  have hDeltaOneCeRSqLe : (δ₁ + ce) * r ^ 2 ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hRSqLeRSqPSq hu0
  have hEZeroLOneLe : (e₀ + L) * 1 ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hOneLeRSqPSq hEZeroAddLNonneg
  have hDeltaCeRSqPLe : (δ + ce) * (r ^ 2 * p) ≤ (δ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hRSqPLeRSqPSq (by linarith)
  have hScaledErrorSumLe : (r ^ 2 * p ^ 2) * (6 * (δ₁ + ce) + 4 * (e₀ + L) + 20 * δ + 20 * ce) ≤
      (r ^ 2 * p ^ 2) * (30 * (δ + δ₁ + η)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h1, h2, h4, h5, hDeltaOneCeRSqPLe, hEZeroLRPLe, hDeltaOneCeRSqLe, hEZeroLOneLe, hDeltaCeRSqPLe, hScaledErrorSumLe]

set_option maxHeartbeats 800000 in
theorem exists_expansion_refined (hH : BandApproximantExists) : ∃ threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold ≤ ce → ∃ c : ℕ, ∀ {B x bound Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {m e e₃ e'' : ℕ} {U R D o δ δ₁ Λ e₀ : ℝ} (v : StructuralData w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → admissibleDefect ce c C₀ B x bound Θ sc h η (Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ bound →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    HasUniformPathApproximation v R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) v (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, CellStableFamily w sc (2 ^ e₃) (boundedStepFamily h η P α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd v (StructuralData.stack fun α => (ζ α).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → AsympMonotone v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ →
    e₃ + sc.n ≤ e → e'' + sc.n ≤ e₃ → 5 * sc.n ≤ e'' →
    Nonempty (HasLocalProductExpansion w sc h η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
      (Real.sqrt (30 * sc.n * (δ + δ₁ + η)))) := by
  obtain ⟨ceTopWindowThreshold, C₁, hsup⟩ := exists_good_modulus_top_window hH
  obtain ⟨ceTwo, C₂, -, -, hCrossEnergyBoundSpec⟩ := crossEnergy_le hH
  obtain ⟨weightThreshold, hRestrictedDominatingStateSpec⟩ := SieveParams.exists_restricted_dominating_state
  obtain ⟨ceThree, hAdmissibleDefectScaleSpec⟩ := admissibleDefect_scale_consequences (max weightThreshold 8)
  refine ⟨max ceTopWindowThreshold (max ceTwo ceThree), max (max weightThreshold 8) (max C₁ C₂), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hs1⟩ := hsup ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hSqrtAux2⟩ := hCrossEnergyBoundSpec ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hAdmissibleDefectConsequences⟩ := hAdmissibleDefectScaleSpec ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 10), ?_⟩
  intro B x bound Θ w sc h η σ _ _ _ P m e e₃ e'' U R D o δ δ₁ Λ e₀ v hx hS hTPowDivThirtyTwoLeU hULeTPowDivTwo hRBound hRLeTheta hD0 hDEstimate hONonneg hOLeTNegHalfPow
    hmn hELogTwo hDeltaNonneg hδ1 hDeltaOneNonneg hDeltaLeOne2 hP hwAux7 hValSub4 hCellStackLe hLambdaNonneg hLeTheta2 he0Prop hEZeroLeQuarterPow hAsympMonotone hSmallE he'' hInvFive
  have hS1 : admissibleDefect ce c₁ C₁ B x bound Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hS2 : admissibleDefect ce c₂ C₂ B x bound Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hSBound : admissibleDefect ce c₃ (max weightThreshold 8) B x bound Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (le_max_left _ _) le_rfl
  obtain ⟨hScaleOk, hELeInvPow, hTLeSq, hTLo, hLoLeY, -, hApply, hSumLe, hThetaLeT, hTLeH⟩ := hAdmissibleDefectConsequences hx hSBound
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.step.ge
  have hThetaPos : 0 < Θ := by linarith
  have hBoundLeTheta : bound ≤ Θ := hS.hScaleBoundLeTheta
  have hEtaPos : 0 < η := hS.etaPos
  have hEtaLeInvTenThousand : η ≤ 1 / 10000 := hS.step.scaleEta_pos_le_one
  have hInvThetaLeEta : Θ⁻¹ ≤ η := (inv_le_comm₀ hEtaPos hThetaPos).mp hS.step.eta
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hCardSigmaLeTheta : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hLogHTLeTheta : Real.log (h * sc.T) ≤ Θ := hS.step.hT
  have hLogTLeLogHT : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos hTLeSq
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hTenLeMaxExponent : (10 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ) := by
    exact_mod_cast (by simp : 10 ≤ max (max c₁ c₂) (max c₃ 10))
  have hTenLogTLeN : 10 * Real.log sc.T ≤ sc.n := by
    linarith [hS.hLogHTLeN, mul_le_mul_of_nonneg_right hTenLeMaxExponent hLogTNonneg,
      mul_le_mul_of_nonneg_left hLogTLeLogHT (by positivity : (0 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ))]
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    have hY : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) hY
  have hNLeTheta : (sc.n : ℝ) ≤ Θ := by
    linarith [hS.step.hSymm, mul_le_mul_of_nonneg_left hOneLeLogY (by positivity : (0 : ℝ) ≤ sc.n)]
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by linarith
  set t : ℝ := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have hSmallTPos : 0 < t := Real.rpow_pos_of_pos hTPos _
  have hrp : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 10 ^ 5) = t ^ k := by
    intro k; rw [ht, ← Real.rpow_natCast (sc.T ^ (1 / 10 ^ 5 : ℝ)) k, ← Real.rpow_mul hTPos.le]; congr 1; ring
  have hThetaLeSmallT : Θ ≤ t :=
    (le_self_pow₀ (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right weightThreshold 8)).ne').trans hThetaLeT
  have hHundredLeSmallT : 100 ≤ t := by linarith
  have hOneLeSmallT : 1 ≤ t := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab => pow_le_pow_right₀ hOneLeSmallT hab
  have hA : sc.T ^ (1 / 1000 : ℝ) = t ^ 100 := by rw [← hrp]; norm_num
  have hTHalfEqSmallTPow : sc.T ^ (1 / 2 : ℝ) = t ^ 50000 := by rw [← hrp]; norm_num
  have hTEqSmallTPow : sc.T = t ^ 100000 := by rw [← hrp]; norm_num
  have hHundredMulSmallTLeSq : 100 * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hHundredLeSmallT hSmallTPos.le
  have hTenThousandMulSmallTLeCube : 10000 * t ≤ t ^ 3 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right hHundredMulSmallTLeSq hSmallTPos.le, mul_le_mul_of_nonneg_left hHundredLeSmallT hSmallTPos.le]
  have hHundredMulSmallTPowHundredLeNext : 100 * t ^ 100 ≤ t ^ 101 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left hHundredLeSmallT (pow_nonneg hSmallTPos.le 100)]
  have hPowMonoLarge := hmono 101 100000 (by norm_num)
  have hSmallTSqLeSmallTPowHundred := hmono 2 100 (by norm_num)
  have hSmallTCubeLeSmallTPowHundred := hmono 3 100 (by norm_num)
  have hTLePowHundred : t ≤ t ^ 100 := by simpa using hmono 1 100 (by norm_num)
  have htT : t ^ 100 ≤ sc.T := by rw [hTEqSmallTPow]; exact hmono 100 100000 (by norm_num)
  have hThetaLeScaleT : Θ ≤ sc.T := by linarith
  rw [hA] at hTPowDivThirtyTwoLeU hULeTPowDivTwo
  have hTFourLeTwoPowN : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ sc.n)]
  have hpow2 : ∀ a b : ℕ, a + sc.n ≤ b → (2 : ℝ) ^ a * sc.T ^ 4 ≤ (2 : ℝ) ^ b := fun a b hab =>
    calc (2 : ℝ) ^ a * sc.T ^ 4 ≤ 2 ^ a * 2 ^ sc.n := mul_le_mul_of_nonneg_left hTFourLeTwoPowN (by positivity)
      _ = 2 ^ (a + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have hELeInvTPowWeight : sc.e ≤ (sc.T ^ weightThreshold)⁻¹ :=
    hELeInvPow.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (le_max_left _ _)))
  have hUT : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith
  have hUAddLogTLeTPow : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have hUniformWeightApproximations : HasUniformWeightApproximations w sc h η m 0 (MatrixExpBound.topScaleIndex η) (3 * sc.n * Real.log sc.Y) (U + 30 * Real.log sc.T)
      (5 * sc.n * Real.log 2) := (hs1 (w := w) hx hS1 hmn hUT).1
  have hCardSigmaLeTPow : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have hOneLeSqrtN : 1 ≤ Real.sqrt sc.n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hSqrtNLeN : Real.sqrt sc.n ≤ sc.n := by
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ sc.n),
      mul_le_mul_of_nonneg_left hOneLeSqrtN (Real.sqrt_nonneg (sc.n : ℝ))]
  have hSqrtNLeTPow : Real.sqrt sc.n ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have hGramBound5 : ∀ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α) ≤ sc.n := fun α =>
    (hSqrtAux2 (w := w) hx hS2 hmn hP α).trans (by exact_mod_cast hmn)
  have hSelfPairingLe : ∀ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α) ≤ Real.sqrt sc.n ^ 2 := fun α => by
    rw [Real.sq_sqrt (by positivity)]; exact hGramBound5 α
  have hLogTwoPowAddLogTLeU : ∀ α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    push_cast; rw [Real.log_pow]; linarith
  have hPowScaleLe : ∀ α : σ, ((2 ^ e'' : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e₃ : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ he''
  have hTwoPowEThreeScaledLe : ∀ α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ hSmallE
  have hFiveNLogTwoLeLogTwoPow : ∀ α : σ, 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e'' : ℕ) : ℝ) := fun _ => by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hInvFive) (Real.log_nonneg (by norm_num))
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTwelveThetaLeCeilLogTwo : 12 * Θ ≤ (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    have := Nat.le_ceil (12 * Θ / Real.log 2); rwa [div_le_iff₀ hLogTwoPos] at this
  have hku : (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ 12 * Θ + 1 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Θ / Real.log 2)) hLogTwoPos
    rw [add_mul, div_mul_cancel₀ _ hLogTwoPos.ne'] at this
    linarith [Real.log_two_lt_d9]
  have hTwoPowEScaledLeCeilPow : ∀ α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) := fun _ => by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hQ : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ∧
      Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T := fun _ => by
    push_cast; rw [Real.log_pow]
    exact ⟨by linarith [hS.step.hSymm], by linarith⟩
  have hnorm : ∀ X, Uniform2 X → norm2 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← unselectedFactor_eq_normFromZero v X hX, hTHalfEqSmallTPow]
    have h1 := ZetaTheory.DefectVanishesOn.UnselectedFactorBounds.unselectedFactor_le_of_wittInputs hRBound hONonneg hwAux7
    have h2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
    have h3 := hmono 2 50000 (by norm_num)
    linarith
  have hLogProdTwoPowEq : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) = (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; push_cast; rw [Real.log_pow]
  have hCardLogNonneg : 0 ≤ (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by positivity
  have hCardLogLeThetaSq : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ :=
    mul_le_mul hCardSigmaLeTheta (hELogTwo.trans hBoundLeTheta) (by positivity) hThetaPos.le
  obtain ⟨s, hSEqSqrt⟩ : ∃ s : ℝ, s = Real.sqrt (1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hSEqSqrt]; exact Real.sqrt_nonneg _
  have hSqrtAux2 : s ^ 2 = 1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) := by
    rw [hSEqSqrt, Real.sq_sqrt (by rw [hLogProdTwoPowEq]; linarith)]
  have hs1 : 1 ≤ s := by
    rw [hSEqSqrt]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [hLogProdTwoPowEq]; linarith)
  have hSLeTwoTheta : s ≤ 2 * Θ := by
    have hsq : s ^ 2 ≤ (2 * Θ) ^ 2 := by rw [hSqrtAux2, hLogProdTwoPowEq]; linarith [mul_le_mul_of_nonneg_left hHundredLeTheta hThetaPos.le]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_sq (by positivity)] at this
  have hSLeT : s ≤ sc.T := by linarith
  have hLogProdLeSSq : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) ≤ s ^ 2 := by rw [hSqrtAux2]; linarith
  have hLogRatioLe : Real.log (s / sc.T⁻¹) ≤ 2 * Real.log sc.T := by
    rw [div_inv_eq_mul]
    calc Real.log (s * sc.T) ≤ Real.log (sc.T * sc.T) :=
          Real.log_le_log (mul_pos (by linarith) hTPos) (mul_le_mul_of_nonneg_right hSLeT hTPos.le)
      _ = 2 * Real.log sc.T := by rw [Real.log_mul hTPos.ne' hTPos.ne']; ring
  have hLogRatioNonneg : 0 ≤ Real.log (s / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs1 hOneLeT)
  have hRAddErrorLeThetaCube : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ Θ ^ 3 := by
    have hSLogTermBound : s * (1 + Real.log (s / sc.T⁻¹)) ≤ (2 * Θ) * (1 + 2 * Θ) :=
      mul_le_mul hSLeTwoTheta (by linarith) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hHundredLeTheta (sq_nonneg Θ), mul_le_mul_of_nonneg_left hHundredLeTheta hThetaPos.le]
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := (pow_le_pow_left₀ hThetaPos.le hThetaLeSmallT 3).trans (hSmallTCubeLeSmallTPowHundred.trans htT)
  have hX : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ sc.T := hRAddErrorLeThetaCube.trans hThetaCubeLeT
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hTLeH
  have hDLeScaledHTSq : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    have h5 : (100 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) hHundredLeSmallT 5
    have hBillionMulSmallTLeSixthPow : 10 ^ 9 * t ≤ t ^ 6 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right h5 hSmallTPos.le]
    have h7 := hmono 6 100 (by norm_num)
    have hScaledThetaLeTSq : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left hOneLeT hTPos.le]
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hScaledThetaLeTSq h0.le]
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hTPos
  have hTMulUEqOne : sc.T * u = 1 := mul_inv_cancel₀ hTPos.ne'
  have hULeOneHundredth : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hHundredLeT
  have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := by linarith
  have hInvTFour : (sc.T ^ 4)⁻¹ = u ^ 4 := (inv_pow sc.T 4).symm
  have hTMulUFour : sc.T * u ^ 4 = u ^ 3 := by rw [show sc.T * u ^ 4 = (sc.T * u) * u ^ 3 by ring, hTMulUEqOne, one_mul]
  have hTMulUCube : sc.T * u ^ 3 = u ^ 2 := by rw [show sc.T * u ^ 3 = (sc.T * u) * u ^ 2 by ring, hTMulUEqOne, one_mul]
  have hCardMulInvTPowPos : 0 < (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ := mul_pos (by linarith) (by positivity)
  have hτ : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ u ^ 3 := by
    rw [hInvTFour, ← hTMulUFour]; exact mul_le_mul_of_nonneg_right hCardSigmaLeT (by positivity)
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by linarith [pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 3)]
  have hThreeQuartersPowLeSqrt : ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ^ (3 / 4 : ℝ) ≤ Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hCardMulInvTPowPos hτ1 (by norm_num)
  have hSqrtCardLe : Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ≤ u / 6 := by
    have : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ (u / 6) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hULeOneHundredth (sq_nonneg u)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have hTPowLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by rw [hA]; linarith
  have hScaledCardLeUSq : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ * sc.T ^ (1 / 1000 : ℝ) ≤ u ^ 2 := by
    calc _ ≤ u ^ 3 * sc.T := mul_le_mul hτ hTPowLeT (Real.rpow_pos_of_pos hTPos _).le (pow_nonneg hu0.le 3)
      _ = u ^ 2 := by rw [mul_comm]; exact hTMulUCube
  have hFourThetaPowFourLeT : 4 * Θ ^ 4 ≤ sc.T := by
    have h4 := pow_le_pow_left₀ hThetaPos.le hThetaLeSmallT 4
    have h5 := hmono 5 100 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hHundredLeSmallT (pow_nonneg hSmallTPos.le 4)]
  have hκ : hKBound6 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ ^ 2)⁻¹ := by
    unfold hKBound6
    rw [show (2 * Θ ^ 2)⁻¹ = Real.sqrt (((2 * Θ ^ 2)⁻¹) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hsq : ((2 * Θ ^ 2)⁻¹) ^ 2 = (4 * Θ ^ 4)⁻¹ := by rw [inv_pow]; ring
    have huLeInvFourThetaPowFour : u ≤ (4 * Θ ^ 4)⁻¹ := inv_anti₀ (by positivity) hFourThetaPowFourLeT
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left hULeOneHundredth hu0.le]
  have hLambdaTermNonneg : 0 ≤ Λ * hKBound6 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) :=
    mul_nonneg hLambdaNonneg (by unfold hKBound6; exact Real.sqrt_nonneg _)
  have hL : Λ * hKBound6 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ)⁻¹ := by
    calc _ ≤ Θ * (2 * Θ ^ 2)⁻¹ :=
          mul_le_mul hLeTheta2 hκ (by unfold hKBound6; exact Real.sqrt_nonneg _) hThetaPos.le
      _ = (2 * Θ)⁻¹ := by field_simp <;> ring
  have hEZeroLeInvTwoTheta : e₀ ≤ (2 * Θ)⁻¹ := by
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) = (t ^ 50000)⁻¹ := by rw [Real.rpow_neg hTPos.le, hTHalfEqSmallTPow]
    have h2 : 2 * Θ ≤ t ^ 50000 := by linarith [hmono 2 50000 (by norm_num)]
    rw [h1] at hEZeroLeQuarterPow
    exact hEZeroLeQuarterPow.trans (inv_anti₀ (by positivity) h2)
  have hEZeroAddLambdaTermLeEta : e₀ + Λ * hKBound6 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ η := by
    have : (2 * Θ)⁻¹ + (2 * Θ)⁻¹ = Θ⁻¹ := by field_simp <;> ring
    linarith
  have hProductSign : 0 ≤ PrimePowerApproximation.thirdOrderTolerance sc := by unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum; positivity
  have hce : PrimePowerApproximation.thirdOrderTolerance sc ≤ η := by
    have hLeLowDigitSumNine : PrimePowerApproximation.thirdOrderTolerance sc ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
      unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have : PrimePowerApproximation.lowDigitSum sc 9 ≤ Θ ^ (max weightThreshold 8) * PrimePowerApproximation.lowDigitSum sc 9 :=
      le_mul_of_one_le_left (by unfold PrimePowerApproximation.lowDigitSum; positivity) (one_le_pow₀ (by linarith))
    linarith
  have hGNonneg : 0 ≤ ∑ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α) :=
    Finset.sum_nonneg (fun α _ => crossEnergy_nonneg _ _ _)
  have hGUpper2 : ∑ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α) ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc _ ≤ ∑ _α : σ, (sc.n : ℝ) := Finset.sum_le_sum (fun α _ => hGramBound5 α)
      _ = _ := by simp
  obtain ⟨st, -, -⟩ := hRestrictedDominatingStateSpec (q := fun _ : σ => 2 ^ e) (q₂ := fun _ : σ => 2 ^ e₃) (q'' := fun _ : σ => 2 ^ e'')
    (Q := fun _ : σ => 2 ^ ⌈12 * Θ / Real.log 2⌉₊) (S := sc.T ^ (1 / 1000 : ℝ)) (auxScale := h * sc.T ^ 2)
    (S₁ := sc.T) (deltaR := sc.T⁻¹) (scaledRoot := Real.sqrt sc.n) (s := s) (δ' := δ₁) (Λ := Λ) (e₀ := e₀)
    v hScaleOk hELeInvTPowWeight hUniformWeightApproximations hP hCardSigmaLeTPow hOneLeSqrtN hSqrtNLeTPow hSelfPairingLe hUAddLogTLeTPow hLogTwoPowAddLogTLeU hPowScaleLe hTwoPowEThreeScaledLe hFiveNLogTwoLeLogTwoPow hTwoPowEScaledLeCeilPow hQ hwAux7 hValSub4 hnorm hCellStackLe hAsympMonotone hApply
    hs1 hSLeT hLogProdLeSSq hX hDLeScaledHTSq
  have hLogHTSqLeTwoT : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (mul_pos h0 hTPos).ne' hTPos.ne']
    linarith
  have hFourTPowSevenLeH : 4 * sc.T ^ 7 ≤ h := by
    have h1 : sc.T ^ 8 ≤ sc.T ^ (max weightThreshold 8) := pow_le_pow_right₀ hOneLeT (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ sc.T) (pow_pos hTPos 7).le]
  have hDAddLogTermLeDAddH : D + 2 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_left hLogHTSqLeTwoT (by positivity : (0 : ℝ) ≤ 2 * sc.T ^ 6)]
  have hoAddFiveInvTBound : o + 5 * sc.T⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have hFiveLeTTenth : (5 : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
      rw [hA] at this; linarith
    have hTNegNineTenthsEq : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * sc.T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos]; norm_num
    rw [hTNegNineTenthsEq]
    linarith [mul_le_mul_of_nonneg_right hFiveLeTTenth (inv_nonneg.2 hTPos.le)]
  have hSqrtSumBound : Real.sqrt (transferErrorBound sc (∑ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α)) (Fintype.card σ)
      (Real.sqrt sc.n) δ δ₁ e₀ Λ (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card σ) ≤
        Real.sqrt (30 * sc.n * (δ + δ₁ + η)) := by
    apply Real.sqrt_le_sqrt
    unfold transferErrorBound
    exact energy_increment_le hGNonneg hGUpper2 hσ1 hn1 rfl hDeltaNonneg hDeltaOneNonneg hDeltaLeOne2 hProductSign hce (by linarith) he0Prop hLambdaTermNonneg hEZeroAddLambdaTermLeEta
  obtain ⟨s', -⟩ := HasLocalProductExpansion.mono hDAddLogTermLeDAddH hRAddErrorLeThetaCube hoAddFiveInvTBound hSqrtSumBound st
  exact ⟨s'⟩

end ZetaTheory.SieveParams.Sieve
