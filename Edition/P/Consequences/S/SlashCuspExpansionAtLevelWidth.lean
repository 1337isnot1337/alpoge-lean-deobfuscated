/- Reading edition
Uses conjugates of the level translation to obtain a Fourier expansion with zero constant
term for every modular translate of a cusp form.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal Pointwise

private lemma conj_T_pow_level_mem_gamma_zero (M : ℕ) (γ : SL(2, ℤ)) :
    γ * ModularGroup.T ^ (M : ℤ) * γ⁻¹ ∈ Gamma0 M := by
  rw [Gamma0_mem]
  have h : (γ * ModularGroup.T ^ (M : ℤ) * γ⁻¹) 1 0 = -(γ 1 0) ^ 2 * M := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [h]
  push_cast
  simp

private lemma level_mem_conjugate_gamma_zero_strict_periods (M : ℕ) (γ : SL(2, ℤ)) :
    (M : ℝ) ∈ (ConjAct.toConjAct (γ : GL (Fin 2) ℝ)⁻¹ •
      ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, map_inv, Subgroup.mem_inv_pointwise_smul_iff,
    ConjAct.toConjAct_smul]
  refine ⟨γ * ModularGroup.T ^ (M : ℤ) * γ⁻¹, conj_T_pow_level_mem_gamma_zero M γ, ?_⟩
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (M : ℤ)) =
      Matrix.GeneralLinearGroup.upperRightHom (M : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, -map_zpow, -zpow_natCast]
  simp only [map_mul, map_inv, hT]
  rfl

theorem exists_slash_q_expansion_at_level {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2) (γ : SL(2, ℤ)) :
    ∃ b : ℕ → ℂ, b 0 = 0 ∧ ∀ τ : ℍ, HasSum (fun n : ℕ ↦ b n * Function.Periodic.qParam M τ ^ n)
      (((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) τ) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hper := level_mem_conjugate_gamma_zero_strict_periods M γ
  have : Fact (IsCusp OnePoint.infty (ConjAct.toConjAct (γ : GL (Fin 2) ℝ)⁻¹ •
      ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hM' hper⟩
  let F := CuspForm.translate f (γ : GL (Fin 2) ℝ)
  refine ⟨fun n ↦ (qExpansion (M : ℝ) F).coeff n,
    CuspFormClass.qExpansion_coeff_zero F hM' hper, fun τ ↦ ?_⟩
  exact ModularForm.hasSum_qExpansion F hM' hper τ

end ArithmeticResults
