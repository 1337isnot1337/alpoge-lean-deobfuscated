/- Reading edition
Bounds the change in path approximation parameters after adding a scaled point near a
rational approximant or applying a weight cutoff to a stabilizer fixed point.
-/

module
public import P.Zeta.B.BalancedScalePathApproximations
import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
import P.ZeroEstimates.R.RationalBoxSumApproximation
import P.ZeroEstimates.P.ProjectionApproximationAcrossPrimes
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.ModulusTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem approx_add_smul_of_near_rat {S S₁ δ : ℝ} (hr : ScaleConditions2 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.PathApproximation x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {v s : w.A.M.F} {σ : ℝ}
    (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hs : IsRat w.d s (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)))
    (hDistLe28 : dist s v ≤ δ) {η : ℝ} (hη : 1 / S ≤ η) (hEtaLe : η ≤ 1) :
    w.PathApproximation (x ⊞₂ ρ • v) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.output
  obtain ⟨h1, hFourMul, hS, hDeltaLower3, hinv, hOneLe23, hSDelta⟩ := hr.exists_generated_comparable
  have hS₁ := hr.hBase3
  have h5 := hr.pow_five_le
  have hδ1 := hr.hInvLeOne
  have hRhoNonneg : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hSigmaDivDeltaBound : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ hDeltaLower3]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hDeltaLower3)).trans (by linarith)
  have hZeroLogAux : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaLower3]; linarith)
  set upperThreshold := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have hThresholdNonneg : 0 ≤ upperThreshold := by positivity
  have hThresholdUpper : upperThreshold ≤ 100 * S₁ ^ 3 := by
    have : upperThreshold ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hRhoMulThresholdUpper : ρ * upperThreshold ≤ 100 * S₁ ^ 4 := by
    calc ρ * upperThreshold ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ hThresholdUpper hThresholdNonneg (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have hRhoSigmaBound : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have hHundredMulSOneFourthLeS : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hSTenthLeLambda : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hS hη hEtaLe (by linarith) (by linarith) (by linarith)
    (by linarith) hSTenthLeLambda hr' (IsRat.smul w.additionLawsExistIff hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * upperThreshold = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have hLNonneg5 : 0 ≤ Real.log S := by linarith
    have hOneLeSOneFourth : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have hSOneSqLeFourth : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * upperThreshold + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul hSOneSqLeFourth hOneLe23 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * upperThreshold + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) hLNonneg5
    nlinarith
  · show dist u (x ⊞₂ ρ • v) ≤ o + ρ * δ + η
    have e1 := MetricCone.dist_box_eq_of_compatible r (ρ • s) x (ρ • v)
    rw [MetricCone.dist_smul_smul] at e1
    have e2 := mul_le_mul_of_nonneg_left hDistLe28 hRhoNonneg
    have hDistTriangle := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • v)
    nlinarith


theorem approx_cut_out_in_weight {S S₁ δ : ℝ} (hr : ScaleConditions2 S S₁ δ) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η) (hEtaLe : η ≤ 1)
    {Γ : Type} [Fintype Γ] {X : SampleDomain → Γ} (hX : Uniform2 X) {x : w.A.M.F} (hx : Invariant2 X x) (θ : ℝ≥0)
    (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2)
    {R D o : ℝ} (h : w.PathApproximation x R D o) (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η ≤ S₁)
    (hD : D ≤ S / 4) :
    w.PathApproximation (cut2 w.A.toEquivariantModel θ x) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η)
      (D + S₁ ^ 6 * Real.log S) (o + θ * δ + 3 * η) := by
  obtain ⟨h1, hFourMul, hS, hDeltaLower3, hinv, hOneLe23, hSDelta⟩ := hr.exists_generated_comparable
  have hS₁ := hr.hBase3
  have h5 := hr.pow_five_le
  have hδ1 := hr.hInvLeOne
  have hRDerived := hr.four_mul_pow_six_mul_log_le_half
  have hind : PrimeCoordinates.Indep X (fun _ : SampleDomain => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [Locality.prob_eq_one (A := fun ω => (fun _ : SampleDomain => ()) ω = z) (fun _ => Subsingleton.elim _ _), mul_one]
    exact Locality.prob_congr (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hX hind
  have hCutOutEq : cut2 w.A.toEquivariantModel θ x = stabilizerProj X (x ⊞₂ θ • B.neg2 w.A.toEquivariantModel) := signedStep_eq hB hx θ
  have hPartitionNormLeSigma : norm2 (partitionValue w.A.toEquivariantModel X) ≤ σ := by
    have h2 : norm2 (partitionValue w.A.toEquivariantModel X) ^ 2 ≤ σ ^ 2 := by rw [normFromZero_partitionElement_sq hX.1, Uniform2.H hX]; exact hH
    nlinarith [normOf_nonneg (partitionValue w.A.toEquivariantModel X)]
  have hnN : norm2 (B.neg2 w.A.toEquivariantModel) = norm2 (partitionValue w.A.toEquivariantModel X) := by
    have ho : B.top w.A.toEquivariantModel ⊞₂ B.neg2 w.A.toEquivariantModel = 0 := SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) B
    have e := dist_self_box (B.top w.A.toEquivariantModel) (B.neg2 w.A.toEquivariantModel)
    rw [ho] at e
    have e2 := dist_self_box (0 : w.A.M.F) (B.top w.A.toEquivariantModel)
    rw [zero_box] at e2
    rw [← e, dist_comm, e2, SignedDigitExpansion.Is.top hB]
  have hMovedProperty : ((PartitionPath.negStep ⊤ B.I).move B.g.1).IsFinitelyAdapted := (negStep_top_adapted B.I).move B.g.2
  have hneg : B.neg2 w.A.toEquivariantModel = w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ B.I).move B.g.1) := by
    rw [SignedDigitExpansion.neg2, indexElement]
    exact smul_F_of_adapted B.g (negStep_top_adapted B.I)
  obtain ⟨s, hs, hDistLe28, -⟩ := exists_rat_near_adapted w.additionLawsExistIff hMovedProperty hσ hDeltaLower3 hδ1 (by
    show norm2 (w.A.toEquivariantModel.F _) ≤ σ
    rw [← hneg, hnN]; exact hPartitionNormLeSigma)
  rw [← hneg] at hDistLe28
  have hEtaPos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hInvSLeEta : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) hFourMul) hη
  have hZeroLogAux : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaLower3]; linarith)
  have hThresholdNonneg : 0 ≤ 20 * (θ : ℝ) * σ * (1 + Real.log (σ / δ)) := by positivity
  have hA1 := approx_add_smul_of_near_rat hr h (by linarith) hD θ hθ hσ hSigmaLeSOne hs hDistLe28 hInvSLeEta hEtaLe
  have hLNonneg5 : 0 ≤ Real.log S := by linarith
  have hFourthLogLeSixthLog : 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
    have : 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have hsq : (2 * 10 ^ 6 : ℝ) ≤ S₁ ^ 2 := by nlinarith
      have hSOneFourthNonneg : 0 ≤ S₁ ^ 4 := by positivity
      calc 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := mul_le_mul_of_nonneg_right hsq hSOneFourthNonneg
        _ = S₁ ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right this hLNonneg5
  have hA2 := approx_stabilizer_proj hr hA1 (by linarith) (by nlinarith) hX.1 hη hEtaLe
  rw [hCutOutEq]
  obtain ⟨u, hu, hud⟩ := hA2
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · linarith
  · have : 2 * 10 ^ 6 * S₁ ^ 4 + 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
      have hPowerSumLeSixth : 2 * 10 ^ 8 * S₁ ^ 5 + 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ * S₁ ^ 5 := by
        have hFourthLeFifth : S₁ ^ 4 ≤ S₁ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
        have hSOneFifthNonneg : 0 ≤ S₁ ^ 5 := by positivity
        nlinarith
      calc _ ≤ S₁ * S₁ ^ 5 := by linarith
        _ = S₁ ^ 6 := by ring
    nlinarith
  · linarith

end ZetaTheory.TransferCertificate.ModulusTransfer
