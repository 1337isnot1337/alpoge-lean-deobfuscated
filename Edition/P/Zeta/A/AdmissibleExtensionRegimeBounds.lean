/- Reading edition
Verifies that for sufficiently large parameters, a realization satisfies the admissible
extension conditions for both modulus parameters together with the relative scaling
inequality between them.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RegimeChecks

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem scaleFilter :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound Support2.q ∧ IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound R.q' ∧
      (Fintype.card Support2.w.D : ℝ) * R.q' ≤ R.sc'.τ * Support2.q / 32 := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ?_⟩
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have hLogQNonneg2 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  refine ⟨(128 * max B 0 + Real.log (Q : ℝ) + 2) ^ 4 + 8, fun Support2 R hx => ?_⟩
  have hS0 : 2 ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2 := by linarith
  have hEightLeX : (8 : ℝ) ≤ Support2.x := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2) 4]
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  obtain ⟨s, hs0, hSPowEqX⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = Support2.x := ⟨√(√Support2.x), Real.sqrt_nonneg _, by
    calc √(√Support2.x) ^ 4 = (√(√Support2.x) ^ 2) ^ 2 := by ring
      _ = Support2.x := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0.le]⟩
  have hsS : 128 * max B 0 + Real.log (Q : ℝ) + 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hs0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have spos : 0 < s := by linarith
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  have hLogXLeFourS : Real.log Support2.x ≤ 4 * s := by
    have h1 : Real.log Support2.x = 4 * Real.log s := by rw [← hSPowEqX, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos spos
    linarith
  have hc1 : 1 ≤ c := le_trans R.hOneLeCH R.hCHLeC
  have hT : (100 : ℝ) ≤ Support2.sc.T := Support2.sc.hundred_le_T
  have hTLeTPow : Support2.sc.T ≤ Support2.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hh : Support2.sc.T ≤ Support2.h := le_trans hTLeTPow Support2.hSieve2.hPowLeH
  have hHLeHT : Support2.h ≤ Support2.h * Support2.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have hHLeLo : Support2.h ≤ Support2.sc.lo :=
    le_trans hHLeHT (le_trans (le_self_pow₀ (by nlinarith) (by omega)) Support2.hSieve2.lamLower)
  have hOneLeLo : (1 : ℝ) ≤ Support2.sc.lo := by linarith
  have hLoLeY : Support2.sc.lo ≤ Support2.sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := R.sc'.ω.S) (f := R.sc'.ω.w)
      (by rw [R.sc'.ω.weightSum3]; norm_num)
    have hw := R.sc'.bounded2 P hP
    rw [R.hLoPrimeEq, R.Y'_eq] at hw
    linarith [hw.1, hw.2]
  have hOneLeY : (1 : ℝ) ≤ Support2.sc.Y := by linarith
  have hYPos : (0 : ℝ) < Support2.sc.Y := by linarith
  have hLogYNonneg : 0 ≤ Real.log Support2.sc.Y := Real.log_nonneg hOneLeY
  have hLogYUpper : Real.log Support2.sc.Y ≤ max B 0 * (4 * s) := by
    have h1 := Support2.hSieve2.hLogBound18
    have h2 : B * Real.log Support2.x ≤ max B 0 * Real.log Support2.x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLogXNonneg
    have h3 : max B 0 * Real.log Support2.x ≤ max B 0 * (4 * s) := mul_le_mul_of_nonneg_left hLogXLeFourS hB'
    linarith
  have hFiveLeQ2 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hFiveLeQ
  have hSmallQPos : (0 : ℝ) < Support2.q := by exact_mod_cast Nat.pos_of_ne_zero Support2.qNeZero.out
  have hExpXSqLeQ : Real.exp (Support2.x ^ 2) ≤ Support2.q := by
    have := Real.exp_le_exp.mpr Support2.xsq_le_log
    rwa [Real.exp_log hSmallQPos] at this
  have hExponentUpper : (Support2.exponentBound : ℝ) ≤ Support2.x * Real.log Support2.x ^ 2 + 1 := by
    unfold ZeroDensityData.exponentBound
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have hQMulYPowLeSmallQ : (Q : ℝ) * Support2.sc.Y ^ (Support2.exponentBound + 4) ≤ Support2.q := by
    refine le_trans ?_ hExpXSqLeQ
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hMr : ((Support2.exponentBound + 4 : ℕ) : ℝ) ≤ s ^ 4 * (4 * s) ^ 2 + 5 := by
      have hLogXSqUpper : Real.log Support2.x ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ hLogXNonneg hLogXLeFourS 2
      have := mul_le_mul_of_nonneg_left hLogXSqUpper hx0.le
      push_cast
      rw [hSPowEqX]
      linarith
    have hMulLogYBound := mul_le_mul hMr hLogYUpper hLogYNonneg (by positivity)
    have hx2 : Support2.x ^ 2 = s ^ 8 := by rw [← hSPowEqX]; ring
    have e1 : s ^ 7 * (128 * max B 0 + Real.log (Q : ℝ) + 2) ≤ s ^ 7 * s :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hs1 : 1 ≤ s := by linarith
    have h7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have e2 : max B 0 * s ≤ max B 0 * s ^ 7 := mul_le_mul_of_nonneg_left h7 hB'
    have hLogQLeMulSPow : Real.log (Q : ℝ) * 1 ≤ Real.log (Q : ℝ) * s ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) hLogQNonneg2
    have hP : Real.log (Q : ℝ) + (s ^ 4 * (4 * s) ^ 2 + 5) * (max B 0 * (4 * s)) ≤ s ^ 8 := by
      nlinarith [mul_nonneg hB' hs0, pow_nonneg hs0 7]
    linarith
  have hQPrimeRealEq : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n := by simp [RefinedSetup.q']
  have hQPrimePos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have hOneLeLoCube : (1 : ℝ) ≤ Support2.sc.lo ^ 3 := one_le_pow₀ hOneLeLo
  have hQPrimeMulLoCubeLeQ : (R.q' : ℝ) * Support2.sc.lo ^ 3 ≤ Support2.q := by rw [hQPrimeRealEq]; exact R.hqLower2
  have hQPrimeLeQ : (R.q' : ℝ) ≤ Support2.q := by nlinarith
  have hd : (Fintype.card Support2.w.D : ℝ) ≤ Support2.x := by
    have hdc : (Fintype.card Support2.w.D : ℝ) ≤ Support2.w.supportedSet := Support2.w.growthBound4.filtrationScore_le_genericInner
    have hCardDUpper := Support2.hSieve2.scale_le_S
    have hLogXLeX : Real.log Support2.x ≤ Support2.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 Support2.w.supportedSet with h1 | h1
    · have : Support2.w.supportedSet ≤ Support2.w.supportedSet ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card Support2.w.D := Nat.cast_nonneg _
  have hXFourthLeQZero : Support2.x ^ 4 ≤ (R.q₀ : ℝ) := by
    have hE : (4 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith [R.ha0_2]) (Nat.cast_nonneg _)
      linarith [R.ha0_2]
    calc Support2.x ^ 4 = Support2.x ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hE)
      _ ≤ R.q₀ := R.hqZeroLower
  have hOneLeZ : (1 : ℝ) ≤ R.Z := by linarith [R.hundred_le]
  have hQZeroLeZ2 : (R.q₀ : ℝ) ≤ R.Z := by
    have hOneLeQ2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ hOneLeQ2 (by omega)
    have hxp : 1 ≤ Support2.x ^ (4 * (a + 30)) :=
      Real.one_le_rpow hx1 (by linarith [R.ha0_2])
    have := R.hZLower
    nlinarith [mul_le_mul_of_nonneg_left hxp (by linarith : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)))]
  have hOneLeCard : 1 ≤ windowProfileFamily2 := by
    by_contra h0
    have hCardEqZero : windowProfileFamily2 = 0 := by omega
    have := R.sc'.hundred_le_T
    have key : ∀ n : ℕ, n = 0 → R.Z ^ n = 1 := fun n hn => by rw [hn, pow_zero]
    rw [R.hTPrimeEq, key windowProfileFamily2 hCardEqZero] at this
    norm_num at this
  have hZT : R.Z ≤ R.sc'.T := by rw [R.hTPrimeEq]; exact le_self_pow₀ hOneLeZ (by omega)
  have hCardDMulLogQLeT : (Fintype.card Support2.w.D : ℝ) * Real.log Support2.q ≤ R.sc'.T := by
    have hl := Support2.log_two_mul_cube_le
    have hLogQNonneg : 0 ≤ Real.log Support2.q := le_trans (sq_nonneg _) Support2.xsq_le_log
    have h1 : (Fintype.card Support2.w.D : ℝ) * Real.log Support2.q ≤ Support2.x * (2 * Support2.x ^ 2) :=
      mul_le_mul hd hl hLogQNonneg hx0.le
    have h2 : Support2.x * (2 * Support2.x ^ 2) ≤ Support2.x ^ 4 :=
      calc Support2.x * (2 * Support2.x ^ 2) = 2 * Support2.x ^ 3 := by ring
        _ ≤ Support2.x * Support2.x ^ 3 := mul_le_mul_of_nonneg_right   (by linarith) (by positivity)
        _ = Support2.x ^ 4 := by ring
    linarith
  have hYPowMulLoPowLe : Support2.sc.Y ^ Support2.exponentBound * Support2.sc.lo ^ 4 ≤ Support2.sc.Y ^ (Support2.exponentBound + 4) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLoLeY 4) (by positivity)
  have hYPowMulLoLe : Support2.sc.Y ^ Support2.exponentBound * Support2.sc.lo ≤ Support2.sc.Y ^ Support2.exponentBound * Support2.sc.lo ^ 4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeLo (by norm_num)) (by positivity)
  have hYPowLeQMulYPow : Support2.sc.Y ^ (Support2.exponentBound + 4) ≤ (Q : ℝ) * Support2.sc.Y ^ (Support2.exponentBound + 4) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hQMulYPowLoPowLe : (Q : ℝ) * (Support2.sc.Y ^ Support2.exponentBound * Support2.sc.lo ^ 4) ≤ Support2.q :=
    le_trans (mul_le_mul_of_nonneg_left hYPowMulLoPowLe (by linarith)) hQMulYPowLeSmallQ
  unfold IsAdmissibleExtension
  rw [R.Y'_eq, R.hLoPrimeEq]
  refine ⟨⟨by linarith, hCardDMulLogQLeT⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    have hmax := R.hqUpper
    have hQLtQPrimeMul : (Support2.q : ℝ) < R.q' * ((Q : ℝ) * Support2.sc.lo ^ 3) := by
      rw [hQPrimeRealEq]; calc (Support2.q : ℝ) < (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 := hmax
        _ = _ := by ring
    have hlhs : Support2.sc.Y ^ Support2.exponentBound * Support2.sc.lo * ((Q : ℝ) * Support2.sc.lo ^ 3) ≤ Support2.q := by
      have : Support2.sc.Y ^ Support2.exponentBound * Support2.sc.lo * ((Q : ℝ) * Support2.sc.lo ^ 3) =
          (Q : ℝ) * (Support2.sc.Y ^ Support2.exponentBound * Support2.sc.lo ^ 4) := by ring
      rw [this]
      exact hQMulYPowLoPowLe
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs hQLtQPrimeMul) (by positivity)).le
  · have := Real.log_le_log hQPrimePos hQPrimeLeQ
    have hl : (Fintype.card Support2.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card Support2.w.D : ℝ) * Real.log Support2.q :=
      mul_le_mul_of_nonneg_left this hCardDNonneg
    linarith
  ·
    have hApply := R.hGridAdmissible
    have hInvBetaLeTau : R.gridPoint.β⁻¹ ≤ R.sc'.τ := hApply.1.1.2
    have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
    have hBetaPos : 0 < R.gridPoint.β := by
      refine lt_of_lt_of_le ?_ R.hGridBetaLower
      have : 0 < Support2.h := by linarith
      positivity
    have hQZeroBound := R.hGridBetaUpper
    have h32 : 32 * Support2.x ^ 2 ≤ (R.q₀ : ℝ) ^ 2 := by
      have hx2 : (32 : ℝ) ≤ Support2.x ^ 2 := by
        have := mul_le_mul hEightLeX hEightLeX (by norm_num) hx0.le
        nlinarith
      have e1 : 32 * Support2.x ^ 2 ≤ Support2.x ^ 4 :=
        calc 32 * Support2.x ^ 2 ≤ Support2.x ^ 2 * Support2.x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = Support2.x ^ 4 := by ring
      have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
      exact le_trans e1 (le_trans hXFourthLeQZero (le_self_pow₀ hOneLeQ (by norm_num)))
    have hHNonneg : 0 ≤ Support2.h := by linarith
    have hBetaMulXLeH : R.gridPoint.β * (32 * Support2.x) ≤ Support2.h := by
      have : Support2.h * Support2.x / (R.q₀ : ℝ) ^ 2 * (32 * Support2.x) ≤ Support2.h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h32 hHNonneg]
      nlinarith [mul_le_mul_of_nonneg_right hQZeroBound (by linarith : (0 : ℝ) ≤ 32 * Support2.x)]
    have hHLeLoCube : Support2.h ≤ Support2.sc.lo ^ 3 := le_trans hHLeLo (le_self_pow₀ hOneLeLo (by norm_num))
    have hCardDQPrimeBetaLeQ : 32 * (Fintype.card Support2.w.D : ℝ) * R.q' * R.gridPoint.β ≤ Support2.q := by
      have h1 : 32 * (Fintype.card Support2.w.D : ℝ) * R.q' * R.gridPoint.β ≤ R.q' * (R.gridPoint.β * (32 * Support2.x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 32 * R.q' * R.gridPoint.β)]
      have h2 : (R.q' : ℝ) * (R.gridPoint.β * (32 * Support2.x)) ≤ R.q' * Support2.sc.lo ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans hBetaMulXLeH hHLeLoCube) hQPrimePos.le
      linarith
    have h3 : 32 * (Fintype.card Support2.w.D : ℝ) * R.q' ≤ Support2.q / R.gridPoint.β := by
      rw [le_div_iff₀ hBetaPos]; exact hCardDQPrimeBetaLeQ
    have h4 : Support2.q / R.gridPoint.β ≤ R.sc'.τ * Support2.q := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hInvBetaLeTau hSmallQPos.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith

end ZetaTheory.RegimeChecks
