/- Reading edition
Shows log T ≥ 1 for T ≥ 100, finds a natural number with logarithm in the scale window,
and bounds the norms of good approximants by powers of T.
-/

module
public import P.Zeta.M.MixingStepHypotheses
import P.ZeroEstimates.W.WeightPairingNormEstimates
import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

namespace Internal5

theorem one_le_log_of_hundred_le2 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem exists_nat_log_in_window {T : ℝ} (hT : 100 ≤ T)
    (hBalance6 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have hTPos4 : 0 < T := by linarith
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have hLoNonneg : 0 ≤ lo := Real.rpow_nonneg hTPos4.le _
  have hL := one_le_log_of_hundred_le2 hT
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp hLoNonneg
  have hExpLeCeil : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilLt : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  have hCeilPos : (0 : ℝ) < (⌈Real.exp lo⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (he1.trans hExpLeCeil)
  refine ⟨⌈Real.exp lo⌉₊, by exact_mod_cast hCeilPos, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (⌈Real.exp lo⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos lo) hExpLeCeil
  · have hTwoLeExp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (⌈Real.exp lo⌉₊ : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    have h3 : Real.log (⌈Real.exp lo⌉₊ : ℝ)    ≤ lo + 1 :=
      (Real.log_le_log hCeilPos hle).trans (Real.log_exp _).le
    linarith

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem normFromZero_sq_le_of_dominated (hT : isAdmissible2 sc) {Q r : ℕ} [NeZero Q] [NeZero r]
    {top a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ)
    {ζ : CellStableFamily w sc r a} (hζ : CellApproximationBounds ζ) {X : SampleDomain → ZMod r} (hX : Uniform2 X) :
    norm2 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have hOneLeY : 1 ≤ sc.Y := by linarith [sc.seven_le_Y]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.lo_le_Y⟩
  have hg : crossEnergy sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := (crossEnergy_le_log_Y ha h1 hOneLeY hs).trans hT.2.1
  have hn := (abs_le.mp (hζ.norm_sq_eq_weighted_step_sum X hX)).2
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hInvTLeOne : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

end Internal5

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem normFromZero_mixed_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {ζ : CellStableFamily w sc q (p + (1 - lam) • g)} (hζ : PrimePowerApproximation.CellApproximationBounds ζ)
    {Z : SampleDomain → ZMod q} (hDataZ : Uniform2 Z) :
    norm2 (ζ.Y Z) ≤ 10 * sc.T ^ (1 / 2000 : ℝ) := by
  have hT := H.prime_power_scale_of_bounds
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  obtain ⟨Q, hQNonneg, hLogQ, hQLe⟩ := Internal5.exists_nat_log_in_window hHundredLeT H.width_params_exist
  haveI : NeZero Q := ⟨hQNonneg.ne'⟩
  obtain ⟨J⟩ := (H.exists_good_modulus top H.toBoundedStep.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q hLogQ hQLe
  have hle : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    have h := H.le_top j μ
    have hg := H.hGLeGPrime j μ
    show p j μ + (1 - lam) * g j μ ≤ top j μ
    exact le_trans (by gcongr) h
  have hm : ∀ m, Measurable ((p + (1 - lam) • g) m) := fun m => by
    have h := (H.toBoundedStep.1.1 m).add ((H.toBoundedStep.2.1.1 m).const_smul (1 - lam))
    exact h
  have hn := Internal5.normFromZero_sq_le_of_dominated hT J hm hle hζ hDataZ
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hTPos4.le _
  have hss : s ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have h0 : 0 ≤ norm2 (ζ.Y Z) := dist_nonneg
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self (by positivity) hc
  nlinarith

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
