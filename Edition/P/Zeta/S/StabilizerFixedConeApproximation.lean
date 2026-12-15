/- Reading edition
Constructs a stabilizer-fixed point within S⁻¹³ of a cone sum when its nondegenerate input
agrees sufficiently often with a locally determined approximation.
-/

module

public import P.Zeta.I.IteratedContractionDistance
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ResidueReconstruction

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {Dg : WeightedSupportSystem W}

theorem exists_fixed_point_near_cone_sum (scheme2 : Scheme2 Dg) {n : ℕ} {σ Δ : Type} [Fintype σ] [DecidableEq σ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α)) {ϱ : ℝ≥0} (hGammaLe10 : ∀ α, ∀ μ ∈ admissibleWindow p, A α 0 μ ≤ ϱ)
    {S : ℝ} (hS : 100 ≤ S) (hToNNRealLe : (ϱ : ℝ) ≤ S) {F f : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 F) {V : SampleDomain → Δ}
    (hV : Loc V) (hf : determinedBy f V) (hLogBound28 : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ S ^ 2)
    (hpr : prob (fun ω => F ω ≠ f ω) ≤ S ^ (-77 : ℝ)) :
    ∃ y₀ : W.M.F, Invariant2 V y₀ ∧ dist (ZeroEstimates.Cone.coneSum2 scheme2 n A F) y₀ ≤ S ^ (-13 : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set J : ℝ := S ^ 25 with hJDef2
  have hJPos : 0 < J := by positivity
  have hTwoLeJ : 2 ≤ (⟨J, 0⟩ : Sc).J := by
    show (2 : ℝ) ≤ S ^ 25
    have : S ≤ S ^ 25 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hl : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ (⟨J, 0⟩ : Sc).J := by
    show _ ≤ S ^ 25
    exact hLogBound28.trans (pow_le_pow_right₀ hS1 (by norm_num))
  have hConeBound : ApproxLe 0 (ZeroEstimates.Cone.coneSum2 scheme2 n A) fun E => ϱ • partitionValue W E :=
    AuxiliaryTheory.PrimeCoordinates.app_le_app_iff.1 (ZeroEstimates.Cone.cone_sum_le_scaled_partition scheme2 hA hGammaLe10)
  have hNegPowInv : S ^ (-77 : ℝ) = (S ^ 77)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  have hτ : S ^ (-77 : ℝ) + S ^ (-77 : ℝ) ≤ (⟨J, 0⟩ : Sc).J⁻¹ ^ 3 := by
    show _ ≤ (S ^ 25)⁻¹ ^ 3
    rw [hNegPowInv, inv_pow, ← pow_mul]
    have h2 : (2 : ℝ) ≤ S ^ 2 := by nlinarith
    have hp : (0 : ℝ) < S ^ 75 := by positivity
    have e : (S ^ 77 : ℝ) = S ^ 75 * S ^ 2 := by rw [← pow_add]
    rw [e, ← two_mul, mul_inv, show (25 * 3 : ℕ) = 75 by norm_num]
    have : (S ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hi : 0 < (S ^ 75)⁻¹ := by positivity
    nlinarith
  have hTowerApprox := TowerApproximation.dist_stabilizer_proj_of_approx (s := ⟨J, 0⟩) hTwoLeJ hl (ZeroEstimates.Cone.cone_sum_equivariant_polar scheme2 hA).eqv hConeBound hF hV hf hpr hτ
  refine ⟨stabilizerProj V (ZeroEstimates.Cone.coneSum2 scheme2 n A F), TowerApproximation.fixed_proj V _, hTowerApprox.trans ?_⟩
  have ha0 : (0 : ℝ) ≤ J⁻¹ ^ 3 := by positivity
  have hJInvCubeLeOne : J⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hFieldAux := ZeroEstimates.binEntropy_le_three_mul_rpow ha0 hJInvCubeLeOne
  have hr : (J⁻¹ ^ 3) ^ ((3 : ℝ) / 4) ≤ (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) hJInvCubeLeOne (by norm_num)
  have h23 : (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) = J⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hJInvCubeMul : J⁻¹ ^ 3 * J = J⁻¹ ^ 2 := by
    field_simp
  have hAckLe : TowerApproximation.ackermannBound2 ⟨J, 0⟩ ≤ 2 * J⁻¹ := by
    unfold TowerApproximation.ackermannBound2
    show √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * J) ≤ 2 * J⁻¹
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h13 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  rw [h13]
  have hRhoNonneg : (0 : ℝ) ≤ ϱ := ϱ.2
  have hStepBound : 2 * 0 + 4 * (ϱ : ℝ) * TowerApproximation.ackermannBound2 ⟨J, 0⟩ ≤ 8 * S * J⁻¹ := by
    have := mul_le_mul hToNNRealLe hAckLe (TowerApproximation.ackermann_bound_nonneg _) hS0.le
    nlinarith
  refine hStepBound.trans ?_
  rw [hJDef2, show (S ^ 25 : ℝ) = S ^ 13 * S ^ 12 by rw [← pow_add], mul_inv]
  have h12 : 8 * S ≤ S ^ 12 := by
    have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hi : 0 < (S ^ 13)⁻¹ := by positivity
  have hS12Pos : 0 < S ^ 12 := by positivity
  calc 8 * S * ((S ^ 13)⁻¹ * (S ^ 12)⁻¹) = (S ^ 13)⁻¹ * (8 * S / S ^ 12) := by ring
    _ ≤ (S ^ 13)⁻¹ * 1 := by
        gcongr
        rw [div_le_one hS12Pos]
        exact h12
    _ = (S ^ 13)⁻¹ := mul_one _

end ZetaTheory.GridApproximation.ResidueReconstruction
