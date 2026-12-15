/- Reading edition
Shows that a weight two Fricke eigenform with integral coefficients and nonzero first
coefficient has minimal level by deriving an extra period from any proposed level
reduction.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma one_mem_gamma_zero_strict_periods2 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma has_sum_q_series_of_cusp_form_coefficients {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hf : hasIntegralQCoefficients f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := by
  have h1 := one_mem_gamma_zero_strict_periods2 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simpa [hf'] using ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma cusp_form_eq_of_same_integral_coeffs {M N : ℕ} (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ) (hf : hasIntegralQCoefficients f a) (hg : hasIntegralQCoefficients g a) (τ : ℍ) :
    f τ = g τ :=
  (has_sum_q_series_of_cusp_form_coefficients f a hf τ).unique (has_sum_q_series_of_cusp_form_coefficients g a hg τ)

private lemma lower_unipotent_mem_gamma_zero (N : ℕ) : lowerUnipotent3 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [lowerUnipotent3]

private lemma neg_inv_period_of_fricke_and_lower {M p : ℕ} (hM : 1 ≤ M) (hpDvdM : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (hfr : IsFrickeEigenform f)
    (hinv : ∀ τ : ℍ, f (lowerUnipotent3 (M / p) • τ) =
      denom (lowerUnipotent3 (M / p)) τ ^ (2 : ℤ) * f τ) (τ : ℍ) :
    f ((-(1 / p : ℝ)) +ᵥ τ) = f τ := by
  obtain ⟨w, hw⟩ := hfr
  set c := M / p with hc
  have hMEq6 : (M : ℂ) = p * c := by
    rw [hc]; exact_mod_cast (Nat.mul_div_cancel' hpDvdM).symm
  have hp0 : (p : ℂ) ≠ 0 := by
    rintro h
    have : p = 0 := by exact_mod_cast h
    subst this
    simp at hpDvdM
    omega
  have hMNeZero : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hMulImPos : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast (by omega : 0 < M)) τ.im_pos
  have hu : 0 < (-((M : ℂ) * τ))⁻¹.im := by
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos hMulImPos (Complex.normSq_pos.mpr (neg_ne_zero.mpr (by
      intro h; rw [h] at hMulImPos; simp at hMulImPos)))
  set u : ℍ := UpperHalfPlane.mk _ hu
  have huDef3 : (u : ℂ) = (-((M : ℂ) * τ))⁻¹ := rfl
  have hden : denom (lowerUnipotent3 c) u = c * u + 1 := by
    have h1 : (lowerUnipotent3 c : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp [lowerUnipotent3]
    have h2 : (lowerUnipotent3 c : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [lowerUnipotent3]
    simp [denom, h1, h2]
  have hDenomNeZero : (c : ℂ) * u + 1 ≠ 0 := hden ▸ denom_ne_zero _ u
  have hLowerSmulCoe : ((lowerUnipotent3 c • u : ℍ) : ℂ) = u / (c * u + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [lowerUnipotent3]
  set v : ℍ := (-(1 / p : ℝ)) +ᵥ τ with hvDef
  have hvEq : (v : ℂ) = τ - 1 / p := by
    rw [hvDef, coe_vadd]; push_cast; ring
  have hVNeZero : (v : ℂ) ≠ 0 := v.ne_zero
  have hDenomMulTau : ((c : ℂ) * u + 1) * τ = v := by
    rw [hvEq, huDef3]
    field_simp
    rw [hMEq6]
    field_simp
    ring
  have hSlashAtU : f u = (w : ℤ) * M * (τ : ℂ) ^ 2 * f τ := hw τ u (by
    rw [huDef3]; field_simp)
  have hSlashAtLower : f (lowerUnipotent3 c • u) = (w : ℤ) * M * (v : ℂ) ^ 2 * f v := hw v _ (by
    rw [hLowerSmulCoe, ← hDenomMulTau]
    calc (M : ℂ) * (((c : ℂ) * u + 1) * τ) * (u / ((c : ℂ) * u + 1)) = M * τ * u := by
          field_simp
      _ = -1 := by rw [huDef3]; field_simp)
  have S : f (lowerUnipotent3 c • u) = ((c : ℂ) * u + 1) ^ 2 * f u := by
    rw [hinv u, hden]; norm_cast
  have hw0 : ((w : ℤ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have key : ((w : ℤ) * M * (v : ℂ) ^ 2) * f v = ((w : ℤ) * M * (v : ℂ) ^ 2) * f τ := by
    rw [← hSlashAtLower, S, hSlashAtU, ← hDenomMulTau]; ring
  exact mul_left_cancel₀ (by simp [hw0, hMNeZero, hVNeZero]) key

theorem minimal_level_of_fricke_eigenform : MinimalLevelOfFrickeEigenform := by
  intro M f a hM hfEigen hfSecond hfr
  refine ⟨hM, ⟨f, hfEigen⟩, fun p hp hpDvdM ⟨g, hga⟩ ↦ ?_⟩
  have hinv : ∀ τ : ℍ, f (lowerUnipotent3 (M / p) • τ) =
      denom (lowerUnipotent3 (M / p)) τ ^ (2 : ℤ) * f τ := fun τ ↦ by
    rw [cusp_form_eq_of_same_integral_coeffs f g a hfEigen hga, cusp_form_eq_of_same_integral_coeffs f g a hfEigen hga]
    exact SlashInvariantForm.slash_action_eqn_SL'' g (lower_unipotent_mem_gamma_zero _) τ
  have hper : ∀ τ : ℍ, f ((1 / p : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    have := neg_inv_period_of_fricke_and_lower hM hpDvdM f hfr hinv ((1 / p : ℝ) +ᵥ τ)
    rw [vadd_vadd, neg_add_cancel, zero_vadd] at this
    exact this.symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 ((((1 / p : ℝ) +ᵥ τ : ℍ)) : ℂ) =
      ζ * Function.Periodic.qParam 1 (τ : ℂ) := fun τ ↦ by
    rw [coe_vadd, hζ, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((a m : ℂ) * ζ ^ m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := fun τ ↦ by
    have := has_sum_q_series_of_cusp_form_coefficients f a hfEigen ((1 / p : ℝ) +ᵥ τ)
    rw [hper, hq] at this
    convert this using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (one_mem_gamma_zero_strict_periods2 M) hsum 1
  rw [hfEigen 1, pow_one] at h1
  have hζ1 : ζ = 1 := by
    have ha : (a 1 : ℂ) ≠ 0 := by exact_mod_cast hfSecond
    exact mul_left_cancel₀ ha (h1.trans (mul_one _).symm)
  exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt hζ1

end ArithmeticResults
