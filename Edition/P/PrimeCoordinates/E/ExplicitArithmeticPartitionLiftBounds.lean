/- Reading edition
Bound the log window width and lift approximate partitions at good primes. For
DegreeEstimates d C, C₀ ≥ 10 and 3c + 10 ≤ ScaleConfig.be, approximate u ⊞₂ λ •
partitionValue W by IsRat v with D-increment λ^(3c + 11).
-/

import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescent
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Arithmetic.A.AsymptoticScaleFilterBounds
import P.PrimeCoordinates.A.ArithmeticApproximationScaleBounds
import P.PrimeCoordinates.R.RationalApproximationHypotheses
import P.PrimeCoordinates.B.BudgetCoordinatesAndRationalLifts

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.Scales.ScaleConfig]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
namespace ScaleBounds3
variable {s : Sc} (h : ArithmeticCore.Scales.ScaleBounds3 s)
include h
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.lambdaNNReal : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos.le
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.scaleEta_pos_le_one : 0 < (ArithmeticCore.Scales.etaOfScale s) ∧ (ArithmeticCore.Scales.etaOfScale s) ≤ 1 := ⟨h.errorBound_pos 2, h.errorBound_antitone (Nat.zero_le 2)⟩
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.windowLogWidth_le_eta : windowLogWidth (ArithmeticCore.Scales.etaOfScale s) ≤ (ArithmeticCore.Scales.etaOfScale s) := by
  obtain ⟨h₀, h₁⟩ := h.scaleEta_pos_le_one
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end ScaleBounds3
def _root_.ArithmeticCore.Scales.Small2 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (ArithmeticCore.Scales.scaleParam s) ^ 2
theorem _root_.ArithmeticCore.Scales.eventually_sizeParams_integerLift (n : ℕ) (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k l, 1 ≤ k →
    HasUniformPrimePowerApproximations s n C₀ (lift2 (coord2 (s.budget n C₀ k) l)) := by
  filter_upwards [ArithmeticCore.Scales.eventually_integerLift_sizeParams n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_one_le_base n (C₀ := C₀) (by omega)] with s hLiftSize hb k l hk
  refine hLiftSize _ _ (le_trans ?_ (budget_mono2 hb hk)) (nondegenerate_coord2 (s.two_le_budget n C₀ k) l)
  simp [Sc.budget]
theorem _root_.ArithmeticCore.Scales.eventually_tower_norm_le_one (n : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p}
    (T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)), ∀ j ≤ n, ∀ E, Uniform2 E → norm2 (T.G j E) ≤ 1 := by
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    ArithmeticCore.Scales.eventually_scaleParam_power_absorption n 0 0 (ArithmeticCore.Scales.le_T (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (normOf_nonneg _), (T.G_norm_sq_and_gaussian_moments j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * windowLogWidth (ArithmeticCore.Scales.etaOfScale s) ≤ j * (ArithmeticCore.Scales.invScaleParamPow s) 2 := mul_le_mul_of_nonneg_left hs.windowLogWidth_le_eta (Nat.cast_nonneg _)
    _ ≤ n * (ArithmeticCore.Scales.invScaleParamPow s) 1 := mul_le_mul hj' (hs.errorBound_antitone one_le_two) (hs.errorBound_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [ArithmeticCore.Scales.invScaleParamPow] using hn
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scales.exists_rat_partition_sum_approx (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] (hBeLower : 3 * c + 10 ≤ ArithmeticCore.Scales.ScaleConfig.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {q : ℕ} [NeZero q] (W : SampleDomain → ZMod q) (u : A.M.F) (R D : ℝ),
    Uniform2 W → ArithmeticCore.Scales.Small2 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (ArithmeticCore.Scales.scaleParam s) ^ 2 + 1) (D + s.lam ^ C') ∧ norm2 v ≤ norm2 u + s.lam * (ArithmeticCore.Scales.scaleParam s) / 20 + 2 ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p : PrimeInDyadicInterval C₀ s.J => dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, hApproxSpec, hF⟩ := ArithmeticCore.Scales.exists_rat_approx_partitionElement hA 1 (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega))
  obtain ⟨C₂, hApproxC2, hReduction⟩ := ArithmeticCore.Scales.exists_rat_approx_add_reduction hA h₀ (c + 2) (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_scale_bounds,
    hF,
    hReduction,
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (C₁ + 1) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega))] with s hs hF hReduction hIndexJ q _ W u R D hW hq hu hR hD
  clear hBeLower hApproxSpec hApproxC2
  have hH : 400 * H W ≤ (ArithmeticCore.Scales.scaleParam s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hFSpec, hFDist⟩ := hF W hW.1 (by linarith [entropy_nonneg W])
  have hSmul := hFSpec.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal, ← pow_succ'] at hSmul
  have hl := hs.lam_pos
  have ht := hs.t_pos
  obtain ⟨v, hv, hVDist, red⟩ := hReduction u _ _ _ _ _ hu hSmul (hR.trans (hs.lam_pow_mono (by omega)))
    (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.lam_pow_mono (show 2 ≤ c + 2 by omega), show 0 < s.lam * (ArithmeticCore.Scales.scaleParam s) ^ 2 by positivity])
    (hD.trans (hs.J_le_cube)) (by linarith [hs.J_le_cube])
  refine ⟨v, hv.mono le_rfl ?_, ?_, red.mono (hs.exceptionRate_antitone (by omega)) fun p hp => ?_⟩
  · linarith [hs.add_lam_pow_le_of_lt (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hPartitionLe : norm2 (partitionValue A.toEquivariantModel W) ≤ (ArithmeticCore.Scales.scaleParam s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [normFromZero_partitionElement_sq hW.1]; linarith) (by positivity) |>.2
    have hSmulNormLe : norm2 (s.lambdaNNReal • F) ≤ s.lam * ((ArithmeticCore.Scales.scaleParam s) / 20 + s.invLambdaPow 1) := by
      rw [normOf_smul, hs.lambdaNNReal]
      gcongr
      linarith [norm_le_norm_add_dist F (partitionValue A.toEquivariantModel W)]
    linarith [norm_le_norm_add_dist v (u ⊞₂ s.lambdaNNReal • F), norm_box_le_add u (s.lambdaNNReal • F), hs.exceptionRate_le_one (c + 2), hs.lam_mul_exceptionRate_one]
  · have hReduceDist : dist (A.reduceFiltration p.1 (s.lambdaNNReal • F)) (s.lambdaNNReal • partitionValue (A.res p.1) W) ≤ 1 := by
      rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.lambdaNNReal, ← reduce_partitionElement p.1 hW.1, ← hs.lam_mul_exceptionRate_one]
      gcongr
      exact (lipschitz_reduce p.1 _ _).trans hFDist
    have := dist_box_le_add_dist (A.reduceFiltration p.1 u) (A.reduceFiltration p.1 (s.lambdaNNReal • F)) (A.reduceFiltration p.1 u) (s.lambdaNNReal • partitionValue (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ A.reduceFiltration p.1 (s.lambdaNNReal • F))
      (A.reduceFiltration p.1 u ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) W), hs.exceptionRate_le_one (c + 2)]
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
