/- Reading edition
Combines step estimates and a local factor network hypothesis to derive a transfer
statement for weighted prime frame data.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem normBound_holds : NormBoundReduction := by
  intro infinite_depth_scaling_laws coordinate_bounds_and_support shifted_power_root_bound A d n ι _ _ K dep τ a hK _ w x b hx hNormBound hD
  have growthProp := coordinate_bounds_and_support K hK
  have BoundedWeightEigenbasis := shifted_power_root_bound K hK (IsPlaneNorm dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMono, hComp⟩ := infinite_depth_scaling_laws.patchState
  obtain ⟨hMain3, hL2, hLower2, hKeyTerm⟩ := hK.ceil_inv_log_pow_four_bounds
  set L : ℕ := ⌈K.invLogPow 4⌉₊
  have hx1 : K.HasScaledBounds 1 x := hx.1
  obtain ⟨hfin, hPointEq, hCoeff2⟩ := hx1
  obtain ⟨hrf, hrAux, hrSpec, hrn, -, c, hc1, hcBound, hEstimate⟩ :=
    infinite_depth_scaling_laws.exact.all_statements_of_orthogonal_to_both A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.volume3 hfin hPointEq hLower2
  set r := EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hR5 : K.HasScaledBounds 2 r := by
    unfold ValueContext.HasScaledBounds
    refine ⟨hrf, hrAux.mono (by omega), ?_⟩
    have h0 := hK.d_zero_pos
    push_cast at hCoeff2 ⊢
    linarith
  have hTwoQ : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.Q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))
  have hMid : K.TowerSandwichBounds r := growthProp.mid 2 r hR5 hTwoQ
  have hFrameControl := BoundedWeightEigenbasis.to_frame_control a.F w x (K.invLogPow 60) 100 1 hx
  have hComposition := hComp K.S a.F x (K.invLogPow 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (UnitIntervalModel.foldBelow ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (UnitIntervalModel.admissible_fold _ _) (UnitIntervalModel.lipschitz_fold _ _) hFrameControl
  have hπ := hK.hProb2.1
  have hμ := hK.mu_nonneg
  have hQTen := hK.one_le_lam_pow 10
  have hNearFixed : HasBoundedFibers.HasModApproxInvariantApprox K.S a.F r (K.invLogPow 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    hMono K.S a.F r _ _ _ _ _ _ hComposition le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.invLogPow 60) hMid (hK.errorBound_pos 60).le hNearFixed
  have hIndexJ := hK.j_pos
  have hLamBound := hK.eventually_one_le_lam
  have hLamJ : 0 ≤ K.lam * K.J := by positivity
  have hScaleEstimate2 : (K.Q : ℝ) * K.invLogPow 10 = K.invLogPow 9 := hK.q_mul_inv_log_pow_succ 9
  have hScaleEleven : (K.Q : ℝ) ^ 11 * K.invLogPow 60 = K.invLogPow 49 := hK.q_pow_mul_inv_log_pow_of_eq_add (a := 11) (i := 49) (j := 60) rfl
  have hProduct4 : K.invLogPow 4 * K.invLogPow 4 = K.invLogPow 8 * K.lam := ValueContext.Admissible6.inv_log_pow_mul_inv_log_pow (K := K) 4 4
  have prod_le_pow_forty := hK.hundred_mul_inv_log_pow_le_of_lt (i := 9) (j := 40) (by norm_num)
  have hK949 := hK.hundred_mul_inv_log_pow_le_of_lt (i := 9) (j := 49) (by norm_num)
  have hProductEstimate4 := hK.hundred_mul_inv_log_pow_le_of_lt (i := 8) (j := 9) (by norm_num)
  have hSucc := hK.errorBound_pos 4
  have hTenPow := hK.errorBound_pos 10
  have hErrorFortyPos := hK.errorBound_pos 40
  have t1 : K.invLogPow 10 * K.J * norm2 r.center2 ≤ K.invLogPow 9 * (K.lam * K.J) := by
    calc K.invLogPow 10 * K.J * norm2 r.center2 ≤ K.invLogPow 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans hNormBound) (by positivity)
      _ = (K.Q * K.invLogPow 10) * (K.lam * K.J) := by ring
      _ = K.invLogPow 9 * (K.lam * K.J) := by rw [hScaleEstimate2]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.invLogPow 60 = K.invLogPow 49 * (K.lam * K.J) := by
    rw [← hScaleEleven]; ring
  have hEstimate13 : K.invLogPow 40 * K.J ≤ K.invLogPow 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hLamBound (mul_nonneg hErrorFortyPos.le hIndexJ.le)
    nlinarith
  have zilber_pink_of_orthogonal_to_both : K.invLogPow 49 * (K.lam * K.J) + K.invLogPow 40 * (K.lam * K.J) ≤ K.invLogPow 9 * (K.lam * K.J) :=
    by nlinarith
  have all_statements_of_orthogonal_to_both : 4 * (K.invLogPow 9 * (K.lam * K.J)) ≤ K.invLogPow 8 * (K.lam * K.J) := by nlinarith
  have hDiffBound2 : -localFiltrationValue d a.q a.Λ r + localFiltrationValue d a.q a.Λ x ≤ K.invLogPow 8 * (K.lam * K.J) := by
    have hD' : localFiltrationValue d a.q a.Λ x ≤ 2 * (K.invLogPow 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hcBound
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have hLPos : (0 : ℝ) < L := by exact_mod_cast hLower2
    have h1 : (L : ℝ) * constrainedValue d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.invLogPow 4 * K.J)) := mul_lt_mul_of_pos_left hlt hLPos
    have h2 : (L : ℝ) * (-(K.invLogPow 4 * K.J)) ≤ K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hMain3 (by nlinarith)
    have h3 : K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) = -(K.invLogPow 8 * (K.lam * K.J)) := by
      rw [show K.invLogPow 4 * (-(K.invLogPow 4 * K.J)) = -((K.invLogPow 4 * K.invLogPow 4) * K.J) by ring, hProduct4]; ring
    linarith

end ArithmeticCore.E.InfiniteDepthScaling
