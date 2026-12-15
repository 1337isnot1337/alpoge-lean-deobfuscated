/- Reading edition
Shows the analytic conditions survive multiplying by A^{s/2} with conductor scaled by A,
then verifies them for the completed Dedekind zeta of K rescaled by the discriminant ratio
of L over K.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.SpecialSubvarieties.D.DedekindZetaAnalyticConditions
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma analytic_conditions_mul_cpow (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q A : ℝ)
    (hF : Core.satisfiesAnalyticConditions F c m a b Q) (hA : 0 < A) (hOneLeQA : 1 ≤ Q * A) :
    Core.satisfiesAnalyticConditions (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) c m a b (Q * A) := by
  obtain ⟨hdiff, ⟨C, hC⟩, hZeroCondition, hQ, hCoeffBound, hLogLt⟩ := hF
  have hE : ∀ s : ℂ, ((A : ℝ) : ℂ) ^ (s / 2) = Complex.exp ((Real.log A : ℂ) * (s / 2)) := by
    intro s
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hA.ne'), Complex.ofReal_log hA.le]
  have hMulCpowEqExp : (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) =
      (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) := by
    funext s; rw [hE]
  rw [hMulCpowEqExp]
  have hExpDeriv : ∀ x : ℂ, HasDerivAt (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2)))
      (Complex.exp ((Real.log A : ℂ) * (x / 2)) * ((Real.log A : ℂ) * (1 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => (Real.log A : ℂ) * (s / 2)) ((Real.log A : ℂ) * (1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).const_mul _
    exact h1.cexp
  have hExpDiff : Differentiable ℂ (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) :=
    fun x => (hExpDeriv x).differentiableAt
  have hCNonneg : 0 ≤ C := by
    have h := hC 0
    have h2 : 0 ≤ C * Real.exp (C * ‖(0 : ℂ)‖ ^ (3 / 2 : ℝ)) := le_trans (norm_nonneg _) h
    exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
  refine ⟨hdiff.mul hExpDiff, ?_, ?_, hOneLeQA, hCoeffBound, ?_⟩
  · set L := |Real.log A| with hLDef
    have hLNonneg19 : 0 ≤ L := abs_nonneg _
    refine ⟨(C + L + 1) * Real.exp L, fun s => ?_⟩
    set t := ‖s‖ ^ (3 / 2 : ℝ) with htDef2
    have hTNonneg : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
    have hst : ‖s‖ ≤ 1 + t := by
      rcases le_or_gt ‖s‖ 1 with h | h
      · linarith
      · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
        rw [Real.rpow_one] at this
        linarith
    have hExpNormLe : ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖ ≤ Real.exp L * Real.exp (L * t) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hExponentRe : ((Real.log A : ℂ) * (s / 2)).re = Real.log A * (s.re / 2) := by
        simp [Complex.mul_re, Complex.div_re]
      rw [hExponentRe]
      have h1 : Real.log A * (s.re / 2) ≤ L * ‖s‖ := by
        have h2 : |Real.log A * (s.re / 2)| ≤ L * ‖s‖ := by
          rw [abs_mul, hLDef]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_div]
          have := Complex.abs_re_le_norm s
          have hAbsTwo : |(2 : ℝ)| = 2 := by norm_num
          rw [hAbsTwo]
          linarith [norm_nonneg s]
        exact le_trans (le_abs_self _) h2
      have h3 : L * ‖s‖ ≤ L * (1 + t) := mul_le_mul_of_nonneg_left hst hLNonneg19
      nlinarith
    have hFn := hC s
    rw [norm_mul]
    have hOneLeExpL : 1 ≤ Real.exp L := Real.one_le_exp hLNonneg19
    have hK1 : C ≤ (C + L + 1) * Real.exp L := by nlinarith
    have hK2 : C + L ≤ (C + L + 1) * Real.exp L := by nlinarith
    calc ‖F s‖ * ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖
        ≤ (C * Real.exp (C * t)) * (Real.exp L * Real.exp (L * t)) :=
          mul_le_mul hFn hExpNormLe (norm_nonneg _) (mul_nonneg hCNonneg (Real.exp_pos _).le)
      _ = (C * Real.exp L) * Real.exp ((C + L) * t) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ ((C + L + 1) * Real.exp L) * Real.exp (((C + L + 1) * Real.exp L) * t) := by
          apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
          · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK2 hTNonneg)
  · intro s hs
    apply hZeroCondition s
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd h (Complex.exp_ne_zero _)
  · intro s hs
    have hFs : F s ≠ 0 := by
      intro h
      have := hZeroCondition s h
      linarith
    have hFunEq : (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) =
        F * (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) := rfl
    rw [hFunEq, logDeriv_mul (f := F) (g := fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) s hFs
      (Complex.exp_ne_zero _) (hdiff s) (hExpDiff s), hLogLt s hs, logDeriv_apply, (hExpDeriv s).deriv]
    have hQNeZero : Q ≠ 0 := by linarith
    unfold Core.completionLogDeriv
    rw [Real.log_mul hQNeZero hA.ne']
    field_simp [Complex.exp_ne_zero]
    push_cast
    ring

theorem scaled_dedekind_analytic_conditions (hL : internalERH) (hFE : dedekindZetaFunctionalEquation) (hO : completedHeckeGrowthBound) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] :
    Core.satisfiesAnalyticConditions
      (fun s => ChebyshevBounds.dedekindZetaWitness hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
      (fun n => (ChebyshevBounds.numberFieldMangoldt K n : ℂ)) 1 (nrRealPlaces K + nrComplexPlaces K)
      (nrComplexPlaces K) |(discr L : ℝ)| := by
  have hK0 : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have hLNonneg19 : (discr L : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have hAbsDiscrKPos : 0 < |(discr K : ℝ)| := abs_pos.mpr hK0
  have hAbsDiscrLPos : 0 < |(discr L : ℝ)| := abs_pos.mpr hLNonneg19
  have hOneLeQA : |(discr K : ℝ)| * (|(discr L : ℝ)| / |(discr K : ℝ)|) = |(discr L : ℝ)| := by
    field_simp
  have hOneLeAbsDiscrL : 1 ≤ |(discr L : ℝ)| := by
    have h : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h2 : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := by push_cast; rfl
    rw [← h2]; exact_mod_cast h
  have key := analytic_conditions_mul_cpow _ _ _ _ _ _ _
    (ChebyshevBounds.dedekind_satisfies_analytic_conditions hL hFE hO K) (div_pos hAbsDiscrLPos hAbsDiscrKPos) (by rw [hOneLeQA]; exact hOneLeAbsDiscrL)
  rw [hOneLeQA] at key
  exact key

end

end Chebotarev
end Deduction2
