/- Reading edition
Introduces a parameter regime and proves path-approximation bounds propagate through
monotonicity, pullbacks, scaling, reweighting, pushforward, smoothing, stacking and
modulus restriction or change, with explicit error growth.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
import P.ZeroEstimates.R.RationalBoxSumApproximation
import P.ZeroEstimates.P.ProjectionApproximationAcrossPrimes
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.Zeta.R.RepeatedStackApproximationBounds
import P.Zeta.R.RestrictionAndModulusTransferBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

structure ApproxRegime (S S₁ δ : ℝ) : Prop where
  hHundredLe7 : 100 ≤ S
  hBase3 : 10 ^ 9 ≤ S₁
  hScaleLe10 : S₁ ≤ S
  hPowMulLe2 : S₁ ^ 8 ≤ S
  lo_le2 : 1 / S₁ ≤ δ
  hInvLeOne : δ ≤ 1
  output : ∃ ω : PrimeWeights2, S ^ 140 ≤ ω.Λ

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem pathApprox_mono {y : StructuralData w Γ} {R R' D D' o o' : ℝ} (h : HasUniformPathApproximation y R D o) (hR : R ≤ R') (hD : D ≤ D')
    (ho : o ≤ o') : HasUniformPathApproximation y R' D' o' := by
  exact fun X hX => Setup2.PathApproximation.mono _ (h X hX) hR hD ho

theorem pathApprox_comap {f : Γ' → Γ} (hf : isBalancedMap f) {y : StructuralData w Γ} {R D o : ℝ} (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (comap2 f hf y) R D o := by
  exact fun X hX => h _ (nondegenerate_comp_balanced hf X hX)

theorem smul_compatibility {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (c : ℝ≥0) (hc : (c : ℝ) ≤ S₁) {y : StructuralData w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (y.smul c) (c * R + δ) (c * D + S₁ ^ 6 * Real.log S) (c * o + δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  have hDeltaLower3 : 0 < δ := lt_of_lt_of_le (by have := hr.hBase3; positivity) hr.lo_le2
  have hLogBound28 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hHundredLe7])
  have h6 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (pow_nonneg (by linarith [hr.hBase3]) 6) hLogBound28
  refine ⟨c • r, (IsRat.smul w.additionLawsExistIff hr' c).mono (by linarith) (by linarith), ?_⟩
  show dist (c • r) (c • y.Y X) ≤ c * o + δ
  rw [MetricCone.dist_smul_smul]
  have := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg c)
  linarith

theorem pathApprox_reweight {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (φ : Γ → Θ) {σ : ℝ}
    (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hH : ∀ X : SampleDomain → Γ, Uniform2 X → H (fun o => φ (X o)) ≤ σ ^ 2) {y : StructuralData w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (reweight ρ φ y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 1) * δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  obtain ⟨ω, hΛ⟩ := hr.output
  have hS := hr.hHundredLe7
  have hS₁ := hr.hBase3
  have hScaleLe7 := hr.hScaleLe10
  have hDeltaLower3 : 0 < δ := lt_of_lt_of_le (by positivity) hr.lo_le2
  have hδ1 := hr.hInvLeOne
  have hLogBound28 : 0 < Real.log S := Real.log_pos (by linarith)
  have hPhiXLoc : Loc fun o => φ (X o) := hX.1.comp φ
  obtain ⟨s, hs, hSSpec, -⟩ := exists_rat_near_partition w.additionLawsExistIff hPhiXLoc hσ hDeltaLower3 hδ1 (hH X hX)
  have hRhoNonneg : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hSigmaDivDeltaLeSq : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ hDeltaLower3]
    have : 1 ≤ S₁ * δ := by
      have hDivLe5 := hr.lo_le2
      rw [div_le_iff₀ (by linarith)] at hDivLe5
      linarith
    nlinarith
  have hln : Real.log (σ / δ) ≤ S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hDeltaLower3)).trans (by linarith)
  have hLogRatioNonneg : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaLower3]; linarith)
  set upperThreshold := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have hUpperThresholdNonneg : 0 ≤ upperThreshold := by positivity
  have hRhoThresholdBound : ρ * upperThreshold ≤ 40 * S₁ ^ 4 := by
    have h1 : upperThreshold ≤ 20 * S₁ * (1 + S₁ ^ 2) := by
      rw [hRs]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc ρ * upperThreshold ≤ S₁ * (20 * S₁ * (1 + S₁ ^ 2)) := mul_le_mul hρ h1 hUpperThresholdNonneg (by linarith)
      _ ≤ 40 * S₁ ^ 4 := by nlinarith
  have hRhoSigmaBound : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) := mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have hHundredLeSFifth : 100 ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
  have hSOneFourthLeSFourth : S₁ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by linarith) hScaleLe7 4
  have hHundredPowLe : 100 * S ^ 4 ≤ S ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ S by linarith) 4]
  have hSLeSFifth : S ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ S by linarith) 4]
  have hinv : 1 / S ^ 5 ≤ δ := by
    refine le_trans ?_ hr.lo_le2
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hSFifthPowTenLeLambda : (S ^ 5) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hDLeSFifth : D ≤ S ^ 5 := by linarith
  obtain ⟨u, hu, hud, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hHundredLeSFifth hinv hδ1 (by linarith) (by nlinarith) hDLeSFifth
    (by nlinarith) hSFifthPowTenLeLambda hr' (IsRat.smul w.additionLawsExistIff hs ρ)
  have hLogSFifth : Real.log (S ^ 5) = 5 * Real.log S := by rw [Real.log_pow]; norm_num
  rw [hLogSFifth] at hu
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * upperThreshold = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h3 : (1 : ℝ) ≤ S₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ * 1 := by ring
        _ ≤ S₁ * S₁ ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = S₁ ^ 4 := by ring
    have hR1 : R + ρ * upperThreshold + 1 ≤ 42 * S₁ ^ 4 := by linarith
    have hOneLe23 : 1 ≤ Real.log S := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hLogSNonneg : 0 ≤ Real.log S := by linarith
    have hA : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 * Real.log S :=
      hRhoSigmaBound.trans (le_mul_of_one_le_right (by positivity) hOneLe23)
    have hB : 10 ^ 4 * (R + ρ * upperThreshold + 1) * (5 * Real.log S) ≤ 10 ^ 4 * (42 * S₁ ^ 4) * (5 * Real.log S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) (by linarith)
    have h2 : (10 : ℝ) ^ 18 ≤ S₁ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hS₁ 2
      norm_num at this ⊢
      linarith
    have hSOneSqLeFourth : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6 : (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
        _ = S₁ ^ 6 := by ring
    have hC : 4000 * S₁ ^ 2 + 10 ^ 4 * (42 * S₁ ^ 4) * 5 ≤ S₁ ^ 6 := by linarith
    have hCMulLogS := mul_le_mul_of_nonneg_right hC hLogSNonneg
    have hfin : ρ * (2000 * (σ + 1)) + 10 ^ 4 * (R + ρ * upperThreshold + 1) * (5 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
      nlinarith
    linarith
  · show dist u (y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ≤ o + (2 * ρ + 1) * δ
    have h1 := MetricCone.dist_box_eq_of_compatible r (ρ • s) (y.Y X) (ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o))
    rw [MetricCone.dist_smul_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left hSSpec hRhoNonneg
    have h3 := dist_triangle u (r ⊞₂ ρ • s) (y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o))
    nlinarith

theorem pathApprox_push [Nonempty Φ] {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) {y : StructuralData w (Γ × Φ)} {R D o : ℝ} (hR : R ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) : HasUniformPathApproximation (push y) (R + δ) (D + S₁ ^ 6 * Real.log S) (o + 2 * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_nondegenerate_indep Φ hX.1
  have hXUNondeg : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hind.symm⟩
  rw [push_apply_of_nondegenerate_pair y X U hXUNondeg]
  obtain ⟨r, hr', hd⟩ := h _ hXUNondeg
  obtain ⟨ω, hΛ⟩ := hr.output
  have hS := hr.hHundredLe7
  have hS₁ := hr.hBase3
  have hScaleLe7 := hr.hScaleLe10
  have hSOneFifthLeS : S₁ ^ 5 ≤ S := le_trans (pow_le_pow_right₀ (by linarith [hr.hBase3]) (by norm_num)) hr.hPowMulLe2
  have hDeltaLower3 : 0 < δ := lt_of_lt_of_le (by positivity) hr.lo_le2
  have hδ1 := hr.hInvLeOne
  have hOneLeSOneMulDelta : 1 ≤ S₁ * δ := by
    have hDivLe5 := hr.lo_le2
    rw [div_le_iff₀ (by linarith)] at hDivLe5
    linarith
  set a : ℝ := 2 * S₁ / δ with ha
  have ha0 : 0 ≤ a := by positivity
  have hAMulDelta : a * δ = 2 * S₁ := by rw [ha]; field_simp
  have haS : a ≤ 2 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ hDeltaLower3]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have hNPos : 0 < N := Nat.succ_pos _
  have hASqLeN : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have hNUpper : (N : ℝ) ≤ 4 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have h2 : a ^ 2 ≤ (2 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h4 : (2 : ℝ) ≤ S₁ ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ S₁ by linarith)]
  have h5 : 5 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 5 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have hNLeS : (N : ℝ) ≤ S := by linarith
  have hinv : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le (by linarith) hScaleLe7) hr.lo_le2
  obtain ⟨u, hu, hud, -⟩ := exists_rat_near_projection w.additionLawsExistIff ω hS hinv hδ1 (by linarith) (by linarith) hX.1 hr' hNPos hNLeS
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hASqLeN
  have hSqrtNPos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hNPos)
  have hTwoRDivSqrtNLeDelta : 2 * R / Real.sqrt N ≤ δ := by
    rw [div_le_iff₀ hSqrtNPos]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have hOneLe23 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have hNMulRAddOneBound : (N : ℝ) * (R + 1) ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with h0 | h0
      · exact mul_le_mul hNUpper (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by positivity
        linarith
    have h6 : 4 * 10 ^ 5 * ((4 * S₁ ^ 4 + 2) * (S₁ + 1)) ≤ S₁ ^ 6 := by
      have e1 : (4 * S₁ ^ 4 + 2) * (S₁ + 1) ≤ 10 * S₁ ^ 5 := by nlinarith
      have e2 : 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ ^ 6 := by
        have := mul_le_mul_of_nonneg_right (show (4 * 10 ^ 6 : ℝ) ≤ S₁ by linarith)
          (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
        calc 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
          _ = S₁ ^ 6 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNMulRAddOneBound (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 5)) hOneLe23
    have := mul_le_mul_of_nonneg_right h6 hOneLe23
    nlinarith
  · have h1 := ForwardStep.dist_stabilizerProj_le X r (y.Y (pair2 X U))
    have h2 := dist_triangle u (stabilizerProj X r) (stabilizerProj X (y.Y (pair2 X U)))
    linarith

theorem pathApprox_smoothing {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ)
    (hSigmaLeSOne : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {y : StructuralData w Γ} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (cutOutInWeight θ y) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * θ + 3) * δ) := by
  have hro : ModulusTransfer.ScaleConditions2 S S₁ δ := ⟨hr.hBase3, hr.hPowMulLe2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hBase3]) (by linarith [hr.hBase3])) hr.lo_le2, hr.hInvLeOne, hr.output⟩
  intro X hX
  have hDeltaLower3 : 0 < δ := lt_of_lt_of_le (by have := hr.hBase3; positivity) hr.lo_le2
  have hS : 0 ≤ S := by linarith [hr.hHundredLe7]
  have hη : 1 / (8 * S₁) ≤ δ / 2 := by
    have h := hr.lo_le2
    rw [div_le_iff₀ (by linarith [hr.hBase3])] at h
    rw [div_le_div_iff₀ (by linarith [hr.hBase3]) (by norm_num)]
    linarith
  have hA := ModulusTransfer.approx_cut_out_in_weight hro hη (by linarith [hr.hInvLeOne]) hX (y.fix X hX) θ hθ hσ hSigmaLeSOne hH (h X hX)
    (by linarith [hr.hInvLeOne]) (by linarith)
  have hThetaMulDeltaNonneg : 0 ≤ (θ : ℝ) * δ := mul_nonneg (NNReal.coe_nonneg θ) hDeltaLower3.le
  exact Setup2.PathApproximation.mono _ hA (by linarith [hr.hInvLeOne]) le_rfl (by linarith)

theorem pathApprox_stack {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) {N : ℕ} (hN : 1 ≤ N) {y : StructuralData w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (StructuralData.stack fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  obtain ⟨ω, hΛ⟩ := hr.output
  exact RepeatedStack.witt_inputs_stack_const hr.hHundredLe7 hr.hBase3 hr.hScaleLe10 hr.lo_le2 hr.hInvLeOne ω hΛ hN hR hD h

end One

section PrimeParameters3

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem pathApprox_restrictModulus {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {y : StructuralData w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (restrict2 ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  have hro : ModulusTransfer.ScaleConditions2 S S₁ δ := ⟨hr.hBase3, hr.hPowMulLe2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hBase3]) (by linarith [hr.hBase3])) hr.lo_le2, hr.hInvLeOne, hr.output⟩
  exact ModulusTransfer.witt_inputs_restrict hro hr.lo_le2 ρ hρ q' hσ hSigmaLeSOne hH hR hR' hD h

theorem pathApprox_changeModulus {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : StructuralData w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (changeModulus θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  have hro : ModulusTransfer.ScaleConditions2 S S₁ δ := ⟨hr.hBase3, hr.hPowMulLe2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hBase3]) (by linarith [hr.hBase3])) hr.lo_le2, hr.hInvLeOne, hr.output⟩
  exact ModulusTransfer.witt_inputs_change_modulus hro hr.lo_le2 θ hθ q' hσ hSigmaLeSOne hH hR hR' hD h

end PrimeParameters3

end TransferCertificate

end ZetaTheory
