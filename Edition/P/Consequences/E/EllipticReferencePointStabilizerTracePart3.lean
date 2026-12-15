/- Reading edition
Shows that nonscalar matrices in SL2(ℤ) fixing the elliptic reference point have trace ±1
when c = 0 and trace zero otherwise.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma quadratic_eq_zero_of_modular_smul_eq_self (U : SL(2, ℤ)) (z : ℍ) (h : U • z = z) :
    ((U.1 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 + ((U.1 1 1 - U.1 0 0 : ℤ) : ℂ) * z - ((U.1 0 1 : ℤ) : ℂ) = 0 := by
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    at h1
  have hd : ((U.1 1 0 : ℤ) : ℂ) * z + ((U.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro hd
    rw [hd, div_zero] at h1
    exact z.ne_zero h1.symm
  rw [div_eq_iff hd] at h1
  push_cast
  linear_combination -h1

private lemma scalar_of_zero_off_diag_eq_diag (U : SL(2, ℤ)) (hEntry16 : U.1 1 0 = 0) (hOffDiag9 : U.1 0 1 = 0)
    (hEntry17 : U.1 1 1 = U.1 0 0) : U.1 = U.1 0 0 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hEntry16, hOffDiag9, hEntry17]

theorem trace_of_elliptic_reference_stabilizer (c : ℕ) (U : SL(2, ℤ)) (hU : U • ellipticReferencePoint c = ellipticReferencePoint c)
    (hns : ∀ s : ℤ, U.1 ≠ s • 1) :
    (c = 0 → U.1.trace = 1 ∨ U.1.trace = -1) ∧ (c ≠ 0 → U.1.trace = 0) := by
  have hq := quadratic_eq_zero_of_modular_smul_eq_self U _ hU
  have hDetU : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have := U.2
    rwa [Matrix.det_fin_two] at this
  have hNotSol := fun hEntry16 hOffDiag9 hEntry17 => hns _ (scalar_of_zero_off_diag_eq_diag U hEntry16 hOffDiag9 hEntry17)
  rw [Matrix.trace_fin_two]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hz : ((ellipticReferencePoint c : ℍ) : ℂ) = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
      simp [ellipticReferencePoint, hc]
    rw [hz] at hq
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs : √3 ≠ 0 := by positivity
    have hRe3 := congrArg Complex.re hq
    have hImPos11 := congrArg Complex.im hq
    simp [pow_two] at hRe3 hImPos11
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hfe : (f : ℝ) - a = e := by
      have : ((f : ℝ) - a - e) * √3 = 0 := by linear_combination 2 * hImPos11
      have := (mul_eq_zero.mp this).resolve_right hs
      linarith
    have hFE : f - a = e := by exact_mod_cast hfe
    have hSqrt3 : √3 / 2 * (√3 / 2) = 3 / 4 := by linear_combination h3 / 4
    rw [hSqrt3] at hRe3
    have hb : (b : ℝ) = -e := by linarith
    have hb' : b = -e := by exact_mod_cast hb
    subst hb'
    have hf : f = a + e := by omega
    subst hf
    have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * e)]
    have he : 3 * e ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + e)]
    have haBounds : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have he1 : -1 ≤ e ∧ e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨haBounds, hHarnack2⟩ := haBounds
    obtain ⟨he1, he2⟩ := he1
    interval_cases a <;> interval_cases e <;> simp_all
  · have hz : ((ellipticReferencePoint c : ℍ) : ℂ) = Complex.I := by
      simp [ellipticReferencePoint, hc]
    rw [hz] at hq
    have hRe3 := congrArg Complex.re hq
    have hImPos11 := congrArg Complex.im hq
    simp [pow_two] at hRe3 hImPos11
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hf : a = f := by
      have : (f : ℝ) - a = 0 := by linarith
      exact_mod_cast (sub_eq_zero.mp this).symm
    have hb : b = -e := by
      have : (b : ℝ) = -e := by linarith
      exact_mod_cast this
    subst hf hb
    by_cases he : e = 0
    · exact absurd (hNotSol he (by simp [he]) rfl) id
    · have : 1 ≤ e ^ 2 := by
        rcases lt_or_gt_of_ne he with h | h <;> nlinarith
      have : a ^ 2 ≤ 0 := by nlinarith
      have : a = 0 := by nlinarith
      subst this
      simp

end ArithmeticResults
