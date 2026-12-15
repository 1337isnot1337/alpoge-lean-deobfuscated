/- Reading edition
Combines initial estimates, local factor network bounds, and a comparison principle to
derive a statement for weighted prime frame data.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem transfer_of_initial_consequences : FullStageReduction := by
  intro _ initialInput hInitialConsequence bounded_filtration_laws firstConsequence auxiliaryInput secondConsequence
  intro A d n ι _ _ K dep τ a hK hS N s t y hN hst hrp
  have hAux5 := a.auxiliary_structure_of_components N s t y hN hst hrp
  have hmid : K.TowerSandwichBounds y := (bounded_filtration_laws K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hRep3 := (firstConsequence K hK (IsPlaneNorm dep)).to_frame_control a.F _ y _ 10 (K.Q ^ 10) hrp
  have hNearFixed2 : HasBoundedFibers.HasModApproxInvariantApprox K.S a.F y (N * K.invLogPow 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hRep3
    exact hRep3
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hIndexJ := hK.j_pos
  have hLamBound := hK.eventually_one_le_lam
  have hEntry2 := hK.errorBound_pos 10
  have hInvPowForty := hK.errorBound_pos 40
  have hErr50 := hK.errorBound_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.invLogPow 50 := mul_nonneg (Nat.cast_nonneg N) hErr50.le
  have htop := a.top y (N * K.invLogPow 50) hmid he0 hNearFixed2
  unfold localFiltrationValue at htop
  have hFrameCond := (auxiliaryInput K hK a.F a.F a.finiteBlockFiltration 1 a.hCoordFamily (fun α => (a.size α).2)
    (initialInput K dep τ hK hS).card.2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_mul_q_pow_le_of_lt (show 10 <        59 by norm_num)
  have hNormBound := (secondConsequence K hK a.F _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hFrameCond hrp hrp le_rfl le_rfl hc).2.2.1
  have hX : norm2 y.center2 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.invLogPow 50 := by
    have hw := ((hInitialConsequence K dep τ hK hS).digitWeightEstimate N s t hst).1
    have := (abs_le.1 hNormBound).2
    linarith
  have hQe : (K.Q : ℝ) * K.invLogPow 10 = K.invLogPow 9 := hK.q_mul_inv_log_pow_succ 9
  have hGrowth7 : (K.Q : ℝ) ^ 11 * K.invLogPow 50 = K.invLogPow 39 := hK.q_pow_mul_inv_log_pow_of_eq_add (by norm_num)
  have hEtaBound : K.invLogPow 50 ≤ K.lam := by
    have := hK.errorBound_antitone (show 0 ≤ 50 by norm_num)
    rwa [ValueContext.Admissible6.inv_log_pow_zero] at this
  have hQPowBound2 := hK.hundred_mul_inv_log_pow_le_of_lt (show 9 < 10 by norm_num)
  have hErrLt := hK.hundred_mul_inv_log_pow_le_of_lt (show 9 < 39 by norm_num)
  have hForty2 := hK.hundred_mul_inv_log_pow_le_of_lt (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hIndexJ.le) (zero_le_one.trans hLamBound)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hLamBound
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hIndexJ.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.invLogPow 10 * K.J * norm2 y.center2 ≤ K.invLogPow 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.invLogPow 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg hEntry2.le hIndexJ.le)
  have a2 : K.invLogPow 10 * K.J * (N * K.invLogPow 50) ≤ K.invLogPow 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.invLogPow 10 * K.J * (N * K.invLogPow 50) = (K.invLogPow 10 * K.J * N) * K.invLogPow 50 := by ring
      _ ≤ (K.invLogPow 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hEtaBound (mul_nonneg (mul_nonneg hEntry2.le hIndexJ.le) (Nat.cast_nonneg N))
      _ = K.invLogPow 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.invLogPow 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) = 9 / 10 * K.invLogPow 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have hMulLeftLe : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.invLogPow 50) = K.invLogPow 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hGrowth7]; ring
  have hMulRightLe : K.invLogPow 40 * K.J ≤ K.invLogPow 40 * ((N : ℝ) * K.J * K.lam) := mul_le_mul_of_nonneg_left hP1 hInvPowForty.le
  have hPowLeIterate := mul_le_mul_of_nonneg_right hQPowBound2 hP0
  have hLeftMulLe := mul_le_mul_of_nonneg_right hErrLt hP0
  have hRightMulLe := mul_le_mul_of_nonneg_right hForty2 hP0
  have hCw := mul_nonneg (hK.errorBound_pos 9).le hP0
  linarith
