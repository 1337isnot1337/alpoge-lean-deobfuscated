/- Reading edition
Proves a bundled suite of large-parameter inequalities for an auxiliary setup structure,
controlling inverse scales, powers and logarithms of Z, error terms, and the lower
threshold x¹⁰ ≤ Z.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

set_option maxHeartbeats 800000 in
theorem eventually_scale_param_bounds :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    0 < cappedErrorScale R ∧ cappedErrorScale R ≤ 1 / 4 ∧ cappedErrorScale R ≤ inverseSupportScale R ∧ (Support2.x * (1 + Real.exp (R.Z ^ upperExponent)))⁻¹ ≤ inverseSupportScale R ∧ inverseSupportScale R ≤ 1 ∧
    1 ≤ R.Z ∧ 1 ≤ R.Z ^ 2 ∧ Support2.w.supportedSet * (R.Z + R.Z ^ 2 + 1) ≤ R.Z ^ 20 ∧
    2 * Support2.w.supportedSet * (R.Z + R.Z ^ 2 + 1) * Real.log (2 * (R.Z + R.Z ^ 2 + 1) / cappedErrorScale R) ≤ 3 / 4 * (Support2.I * Support2.h) ∧
    4 * (Support2.w.supportedSet + 1) * (2 * Support2.x ^ (-12 : ℝ) * Real.sqrt (Support2.x * Support2.I) + Support2.x ^ (-12 : ℝ) + 5 * cappedErrorScale R) ≤
      Support2.x ^ (-11 : ℝ) * Real.sqrt (Support2.x * Support2.I) * Real.log Support2.x ∧
    1 ≤ (Support2.x ^ 10).toNNReal ∧ ((Support2.x ^ 10).toNNReal : ℝ) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ⟨64, fun Support2 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have ha := R.ha0_2
  have hZLower2 := R.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ R.Z := by linarith
  have hZPos : (0 : ℝ) < R.Z := by linarith
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hThresholdNonneg : 0 ≤ ZetaTheory.doubleLowerThreshold R.chain2 R.supp := by
    unfold ZetaTheory.doubleLowerThreshold
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.chain2 p).residue_count_nonneg
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hThresholdBound := R.logHeight_le_bound
  set θ := ZetaTheory.doubleLowerThreshold R.chain2 R.supp with hθ
  set E := Real.exp (R.Z ^ upperExponent) with hE
  have hOneLeE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxa : Support2.x ^ (4 * (a + 30)) ≤ R.Z := by
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)
    have hX : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact (le_mul_of_one_le_left hX hq).trans R.hZLower
  have hXPow10 : Support2.x ^ 10 ≤ R.Z := by
    refine le_trans ?_ hxa
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hXLeZ : Support2.x ≤ R.Z := (le_self_pow₀ hx1 (by norm_num)).trans hXPow10
  have hOneLeLogX : 1 ≤ Real.log Support2.x := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ Support2.x by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have hLogLeM : ∀ M : ℝ, 1 ≤ M → Support2.w.supportedSet ^ 10 ≤ M → Support2.w.supportedSet ≤ M := by
    intro M hM hMBound2
    rcases le_or_gt Support2.w.supportedSet 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hMBound2
  have hWeightLeZ : Support2.w.supportedSet ≤ R.Z := hLogLeM _ hOneLeZ R.scale_le_S
  have hWeightLeLogX : Support2.w.supportedSet ≤ Real.log Support2.x := hLogLeM _ hOneLeLogX Support2.hSieve2.scale_le_S
  have hD : 0 < Support2.x * (1 + θ) := mul_pos hx0 (by linarith)
  have hD1 : 1 ≤ Support2.x * (1 + θ) := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have hInvScaleEq : inverseSupportScale R = (Support2.x * (1 + θ))⁻¹ := rfl
  have hdR : cappedErrorScale R = min (inverseSupportScale R) (Support2.x ^ (-14 : ℝ)) := rfl
  have hDensPos : 0 < inverseSupportScale R := by rw [hInvScaleEq]; exact inv_pos.mpr hD
  have hInvScaleLeOne : inverseSupportScale R ≤ 1 := by rw [hInvScaleEq]; exact inv_le_one_of_one_le₀ hD1
  have hXNegPos : 0 < Support2.x ^ (-14 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hXNegTwelvePos : 0 < Support2.x ^ (-12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hXNegMono : Support2.x ^ (-14 : ℝ) ≤ Support2.x ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hXNegSmall : Support2.x ^ (-14 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-14 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have hXNegFourteenEqInv : Support2.x ^ (-14 : ℝ) = (Support2.x ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have hXNegElevenEq : Support2.x ^ (-11 : ℝ) = Support2.x * Support2.x ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have hMinScalePos : 0 < cappedErrorScale R := by rw [hdR]; exact lt_min hDensPos hXNegPos
  have hDeltaLe7 : cappedErrorScale R ≤ Support2.x ^ (-14 : ℝ) := by rw [hdR]; exact min_le_right _ _
  have hDensMul : inverseSupportScale R * Support2.x ^ (-14 : ℝ) ≤ cappedErrorScale R := by
    rw [hdR]
    exact le_min (mul_le_of_le_one_right hDensPos.le (hXNegSmall.trans (by norm_num)))
      (mul_le_of_le_one_left hXNegPos.le hInvScaleLeOne)
  set S := R.Z + R.Z ^ 2 + 1 with hS
  have hZ2 : R.Z ≤ R.Z ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have hSLeThreeZSq : S ≤ 3 * R.Z ^ 2 := by nlinarith
  refine ⟨hMinScalePos, hDeltaLe7.trans hXNegSmall, by rw [hdR]; exact min_le_left _ _, ?_, hInvScaleLeOne, hOneLeZ,
    one_le_pow₀ hOneLeZ, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [hInvScaleEq]
    exact inv_anti₀ hD (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
  ·
    have hZLePow2 : R.Z ≤ R.Z ^ 17 := le_self_pow₀ hOneLeZ (by norm_num)
    calc Support2.w.supportedSet * S ≤ R.Z * S := mul_le_mul_of_nonneg_right hWeightLeZ hS0
      _ ≤ R.Z * (3 * R.Z ^ 2) := mul_le_mul_of_nonneg_left hSLeThreeZSq hZPos.le
      _ = 3 * R.Z ^ 3 := by ring
      _ ≤ R.Z ^ 17 * R.Z ^ 3 := by
          have : (0 : ℝ) ≤ R.Z ^ 3 := by positivity
          nlinarith
      _ = R.Z ^ 20 := by ring
  ·
    set y := 2 * S / cappedErrorScale R with hy
    have hy1 : 1 ≤ y := by
      rw [hy, le_div_iff₀ hMinScalePos]
      linarith [hDeltaLe7.trans hXNegSmall]
    have hLogYNonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hYUpper : y ≤ 2 * S * (Support2.x ^ 14 * (Support2.x * (1 + θ))) := by
      have hYUpperNonneg : 0 ≤ 2 * S * (Support2.x ^ 14 * (Support2.x * (1 + θ))) := by
        have := hD.le
        positivity
      have key : 2 * S ≤ 2 * S * (Support2.x ^ 14 * (Support2.x * (1 + θ))) * (inverseSupportScale R * Support2.x ^ (-14 : ℝ)) := by
        rw [hInvScaleEq, hXNegFourteenEqInv]
        apply le_of_eq
        field_simp
      rw [hy, div_le_iff₀ hMinScalePos]
      exact key.trans (mul_le_mul_of_nonneg_left hDensMul hYUpperNonneg)
    have hM : 2 * S * (Support2.x ^ 14 * (Support2.x * (1 + θ))) ≤ 12 * R.Z ^ 17 * E := by
      have h1 : Support2.x ^ 14 ≤ R.Z ^ 14 := pow_le_pow_left₀ hx0.le hXLeZ 14
      have h2 : Support2.x * (1 + θ) ≤ R.Z * (2 * E) :=
        mul_le_mul hXLeZ (by linarith) (by linarith) hZPos.le
      have h3 : Support2.x ^ 14 * (Support2.x * (1 + θ)) ≤ R.Z ^ 14 * (R.Z * (2 * E)) :=
        mul_le_mul h1 h2 hD.le (by positivity)
      have h4 : 0 ≤ Support2.x ^ 14 * (Support2.x * (1 + θ)) := by have := hD.le; positivity
      calc 2 * S * (Support2.x ^ 14 * (Support2.x * (1 + θ))) ≤ 2 * (3 * R.Z ^ 2) * (R.Z ^ 14 * (R.Z * (2 * E))) :=
            mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = 12 * R.Z ^ 17 * E := by ring
    have hLogYUpper : Real.log y ≤ 12 * R.Z ^ 17 + R.Z ^ upperExponent := by
      have hy0 : 0 < y := by linarith
      have hP : 0 < 12 * R.Z ^ 17 := by positivity
      calc Real.log y ≤ Real.log (12 * R.Z ^ 17 * E) := Real.log_le_log hy0 (hYUpper.trans hM)
        _ = Real.log (12 * R.Z ^ 17) + R.Z ^ upperExponent := by
            rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 12 * R.Z ^ 17 + R.Z ^ upperExponent := by
            linarith [Real.log_le_sub_one_of_pos hP]
    have hW : Real.log y ≤ 13 * R.Z ^ (upperExponent + 17) := by
      have h1 : R.Z ^ 17 ≤ R.Z ^ (upperExponent + 17) := pow_le_pow_right₀ hOneLeZ (by omega)
      have h2 : R.Z ^ upperExponent ≤ R.Z ^ (upperExponent + 17) := pow_le_pow_right₀ hOneLeZ (by omega)
      linarith
    have hP0 : 0 < R.Z ^ (upperExponent + 20) := by positivity
    have hZSqLower : 104 ≤ R.Z ^ 2 := by rw [sq]; nlinarith only [hZLower2]
    have hh : R.Z ^ (10 * (windowProfileFamily2 + upperExponent) + 100) ≤ Support2.h := R.hZPowLeH
    have hZPowLeLargerPow : R.Z ^ (upperExponent + 22) ≤ R.Z ^ (10 * (windowProfileFamily2 + upperExponent) + 100) := pow_le_pow_right₀ hOneLeZ (by omega)
    have hHNonneg : 0 ≤ Support2.h := le_trans (by positivity) hh
    have hSLogYNonneg : 0 ≤ S * Real.log y := mul_nonneg hS0 hLogYNonneg
    calc 2 * Support2.w.supportedSet * S * Real.log y = 2 * Support2.w.supportedSet * (S * Real.log y) := by ring
      _ ≤ 2 * R.Z * (S * Real.log y) := by nlinarith only [hWeightLeZ, hSLogYNonneg]
      _ ≤ 2 * R.Z * (3 * R.Z ^ 2 * (13 * R.Z ^ (upperExponent + 17))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hSLeThreeZSq hW hLogYNonneg (by positivity)) (by           linarith)
      _ = 78 * R.Z ^ (upperExponent + 20) := by ring
      _ ≤ 3 / 4 * (R.Z ^ (upperExponent + 20) * R.Z ^ 2) := by nlinarith only [hP0, hZSqLower]
      _ = 3 / 4 * R.Z ^ (upperExponent + 22) := by ring
      _ ≤ 3 / 4 * Support2.h := by linarith
      _ ≤ 3 / 4 * (Support2.I * Support2.h) := by nlinarith only [hI1, hHNonneg]
  ·
    set s := Real.sqrt (Support2.x * Support2.I) with hs
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx1 hI1)
    have hLogXNonneg : 0 ≤ Real.log Support2.x := by linarith
    have hErrorSumNonneg : 0 ≤ 2 * Support2.x ^ (-12 : ℝ) * s + Support2.x ^ (-12 : ℝ) + 5 * cappedErrorScale R := by
      nlinarith only [hMinScalePos, hXNegTwelvePos, hs1]
    have hErrorSumUpper : 2 * Support2.x ^ (-12 : ℝ) * s + Support2.x ^ (-12 : ℝ) + 5 * cappedErrorScale R ≤ 8 * (Support2.x ^ (-12 : ℝ) * s) := by
      have h1 : cappedErrorScale R ≤ Support2.x ^ (-12 : ℝ) := hDeltaLe7.trans hXNegMono
      have h2 : Support2.x ^ (-12 : ℝ) ≤ Support2.x ^ (-12 : ℝ) * s := le_mul_of_one_le_right hXNegTwelvePos.le hs1
      linarith
    have hc : Support2.w.supportedSet + 1 ≤ 2 * Real.log Support2.x := by linarith
    have hScaledLogXNonneg : 0 ≤ Support2.x ^ (-12 : ℝ) * s * Real.log Support2.x := by
      exact mul_nonneg (mul_nonneg hXNegTwelvePos.le (by linarith)) hLogXNonneg
    calc 4 * (Support2.w.supportedSet + 1) * (2 * Support2.x ^ (-12 : ℝ) * s + Support2.x ^ (-12 : ℝ) + 5 * cappedErrorScale R)
        ≤ 4 * (2 * Real.log Support2.x) * (2 * Support2.x ^ (-12 : ℝ) * s + Support2.x ^ (-12 : ℝ) + 5 * cappedErrorScale R) := by
          nlinarith only [hc, hErrorSumNonneg]
      _ ≤ 4 * (2 * Real.log Support2.x) * (8 * (Support2.x ^ (-12 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left hErrorSumUpper (by linarith)
      _ = 64 * (Support2.x ^ (-12 : ℝ) * s * Real.log Support2.x) := by ring
      _ ≤ Support2.x * (Support2.x ^ (-12 : ℝ) * s * Real.log Support2.x) := mul_le_mul_of_nonneg_right hx hScaledLogXNonneg
      _ = Support2.x ^ (-11 : ℝ) * s * Real.log Support2.x := by rw [hXNegElevenEq]; ring
  ·
    calc (1 : ℝ≥0) = Real.toNNReal 1 := Real.toNNReal_one.symm
      _ ≤ (Support2.x ^ 10).toNNReal := Real.toNNReal_le_toNNReal (one_le_pow₀ hx1)
  ·
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hXPow10

end OutputSplit

end ZetaTheory
