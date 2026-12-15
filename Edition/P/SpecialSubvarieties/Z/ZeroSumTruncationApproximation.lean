/- Reading edition
Shows for entire functions of order 3/2 growth that the derivative of the logarithmic
derivative plus the truncated sum over zeros of multiplicity/(s−ρ)² becomes arbitrarily
small for large radii.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.E.EntireFunctionZeroMultiplicities
import P.SpecialSubvarieties.E.EntireZeroFactorization
import P.SpecialSubvarieties.L.LogDerivDerivativeDiskBound
import P.SpecialSubvarieties.L.LogDerivZeroFactorRemoval

namespace Deduction2
namespace Core
namespace ZeroCount

open Complex Filter Topology Metric

theorem deriv_logDeriv_add_zero_sum_small (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : hasThreeHalvesOrderGrowth F) (s : ℂ)
    (hs : F s ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ T : Finset ℂ, (∀ ρ, ρ ∈ T ↔ F ρ = 0 ∧ ‖ρ - s‖ ≤ R) →
      ‖deriv (logDeriv F) s + ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℂ) / (s - ρ) ^ 2‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hG
  have hFs : 0 < ‖F s‖ := norm_pos_iff.mpr hs
  have hCPos : 0 < C := by
    by_contra h
    push Not at h
    have h1 := hC s
    have h2 : C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |Real.log ‖F s‖| + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 64 * (D + 6 * C) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 1 (max ‖s‖ (A / ε)) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ le_max_left _ _
  have hms : ‖s‖ ≤ m := hm ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hDivLeM : A / ε ≤ m := hm ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨m ^ 2, fun R hR T hT => ?_⟩
  have hRNonneg : 0 ≤ R := le_trans (by positivity) hR
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.sqrt R := ⟨_, rfl⟩
  have huSq : u ^ 2 = R := by rw [hu]; exact Real.sq_sqrt hRNonneg
  have hmLeU : m ≤ u := by rw [hu]; exact (Real.le_sqrt (by linarith) hRNonneg).mpr hR
  have hu1 : 1 ≤ u := le_trans hm1 hmLeU
  have hu0 : 0 ≤ u := le_trans zero_le_one hu1
  have hR1 : 1 ≤ R := by rw [← huSq]; nlinarith
  have hRPos : 0 < R := by linarith
  have hsLeR : ‖s‖ ≤ R := by rw [← huSq]; nlinarith
  obtain ⟨g, hg, hfac, hg0⟩ := exists_entire_factor_removing_finite_zeros F hF s hs T (fun ρ hρ => ((hT ρ).1 hρ).1)
  have hFBound := deriv_logDeriv_eq_add_zero_terms F g hF hg T (analyticOrderNatAt F) hfac s hs
  rw [← hFBound]
  have hgne : ∀ z ∈ ball s R, g z ≠ 0 := by
    intro z hz h0
    obtain ⟨h1, h2⟩ := hg0 z h0
    rw [mem_ball, dist_eq_norm] at hz
    exact h2 ((hT z).2 ⟨h1, hz.le⟩)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ∑ ρ ∈ T, analyticOrderNatAt F ρ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * (3 * R) ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have hRPowPos : 0 < R ^ n := pow_pos hRPos n
  have hBoundary : ∀ w ∈ frontier (ball s (2 * R)), ‖g w‖ ≤ C * Real.exp K / R ^ n := by
    intro w hw
    rw [frontier_ball s (by positivity : (2 * R) ≠ 0), mem_sphere, dist_eq_norm] at hw
    have hP : R ^ n ≤ ‖∏ ρ ∈ T, (w - ρ) ^ analyticOrderNatAt F ρ‖ := by
      rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod₀
      · intro ρ _
        positivity
      · intro ρ hρ
        rw [norm_pow]
        apply pow_le_pow_left₀ hRPos.le
        have h1 := ((hT ρ).1 hρ).2
        have h2 : ‖w - s‖ ≤ ‖w - ρ‖ + ‖ρ - s‖ := by
          calc ‖w - s‖ = ‖(w - ρ) + (ρ - s)‖ := by rw [sub_add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith
    have hwLe : ‖w‖ ≤ 3 * R := by
      have h1 : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by
        calc ‖w‖ = ‖(w - s) + s‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    have hFwLe : ‖F w‖ ≤ C * Real.exp K := by
      refine le_trans (hC w) ?_
      apply mul_le_mul_of_nonneg_left _ hCPos.le
      apply Real.exp_le_exp.mpr
      rw [hK]
      apply mul_le_mul_of_nonneg_left _ hCPos.le
      exact Real.rpow_le_rpow (norm_nonneg _) hwLe (by norm_num)
    rw [le_div_iff₀ hRPowPos]
    calc ‖g w‖ * R ^ n ≤ ‖g w‖ * ‖∏ ρ ∈ T, (w - ρ) ^ analyticOrderNatAt F ρ‖ :=
          mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖F w‖ := by rw [hfac w, norm_mul, mul_comm]
      _ ≤ C * Real.exp K := hFwLe
  have hmax : ∀ z ∈ ball s R, ‖g z‖ ≤ C * Real.exp K / R ^ n := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl hBoundary
    rw [closure_ball s (by positivity : (2 * R) ≠ 0), mem_closedBall]
    rw [mem_ball] at hz
    linarith
  have hFsLe : ‖F s‖ ≤ R ^ n * ‖g s‖ := by
    rw [hfac s, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀
    · intro ρ _
      positivity
    · intro ρ hρ
      rw [norm_pow, norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hT ρ).1 hρ).2 _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = D + K := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact mul_nonneg hCPos.le (Real.rpow_nonneg (by linarith) _)
  have hB0 : 0 < B := by rw [hB]; linarith
  have hLogDiffLe : ∀ z ∈ ball s (4 * (R / 4)), Real.log ‖g z‖ - Real.log ‖g s‖ ≤ B := by
    intro z hz
    rw [show 4 * (R / 4) = R by ring] at hz
    have hgzPos : 0 < ‖g z‖ := norm_pos_iff.mpr (hgne z hz)
    have hgs : 0 < ‖g s‖ := norm_pos_iff.mpr (hgne s (mem_ball_self hRPos))
    have hE : 0 < C * Real.exp K := mul_pos hCPos (Real.exp_pos _)
    have h1 : ‖g z‖ * ‖F s‖ ≤ C * Real.exp K * ‖g s‖ := by
      calc ‖g z‖ * ‖F s‖ ≤ (C * Real.exp K / R ^ n) * (R ^ n * ‖g s‖) :=
            mul_le_mul (hmax z hz) hFsLe hFs.le (div_nonneg hE.le hRPowPos.le)
        _ = C * Real.exp K * ‖g s‖ := by field_simp
    have h2 := Real.log_le_log (mul_pos hgzPos hFs) h1
    rw [Real.log_mul hgzPos.ne' hFs.ne', Real.log_mul hE.ne' hgs.ne',
      Real.log_mul hCPos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := le_abs_self (Real.log C)
    have h4 := neg_abs_le (Real.log ‖F s‖)
    rw [hB, hD]
    linarith
  have hfin := deriv_logDeriv_le_of_log_growth g s (R / 4) B (by positivity) hB0 hg.differentiableOn
    (by rw [show 4 * (R / 4) = R by ring]; exact hgne) hLogDiffLe
  refine le_trans hfin ?_
  have hRpowLe : (3 * R) ^ (3 / 2 : ℝ) ≤ 6 * u ^ 3 := by
    have e1 : (3 * R) ^ (3 / 2 : ℝ) = (3 * R) * Real.sqrt (3 * R) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
        Real.sqrt_eq_rpow]
    have e2 : Real.sqrt (3 * R) = Real.sqrt 3 * u := by
      rw [Real.sqrt_mul (by norm_num), hu]
    have hSqrtThreeLe : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    rw [e1, e2, ← huSq]
    nlinarith [mul_nonneg (pow_nonneg hu0 3) (sub_nonneg.mpr hSqrtThreeLe)]
  have hKu : K ≤ 6 * C * u ^ 3 := by
    calc K = C * (3 * R) ^ (3 / 2 : ℝ) := hK
      _ ≤ C * (6 * u ^ 3) := mul_le_mul_of_nonneg_left hRpowLe hCPos.le
      _ = 6 * C * u ^ 3 := by ring
  have hDLeMul : D ≤ D * u ^ 3 := by
    have h1 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
    nlinarith
  have hBLe : 64 * B ≤ A * u ^ 3 := by
    rw [hB, hA]
    nlinarith
  have hALe : A ≤ ε * u := by
    calc A ≤ u * ε := (div_le_iff₀ hε).mp (le_trans hDivLeM hmLeU)
      _ = ε * u := mul_comm _ _
  have hCubicLe : A * u ^ 3 ≤ ε * u ^ 4 := by
    calc A * u ^ 3 ≤ ε * u * u ^ 3 := mul_le_mul_of_nonneg_right hALe (pow_nonneg hu0 3)
      _ = ε * u ^ 4 := by ring
  have hEpsPow : ε * u ^ 4 = ε * R ^ 2 := by rw [← huSq]; ring
  rw [div_le_iff₀ (by positivity)]
  have hEpsQuarter : ε * (R / 4) ^ 2 = ε * R ^ 2 / 16 := by ring
  rw [hEpsQuarter]
  linarith

end ZeroCount
end Core
end Deduction2
