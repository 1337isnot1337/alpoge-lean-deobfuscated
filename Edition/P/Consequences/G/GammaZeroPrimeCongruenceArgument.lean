/- Reading edition
Proves by contradiction a prime congruence statement for a form on Γ0(M), using invariance
under the congruence subgroup and nonvanishing of p.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.D.DiagonalSlashGammaZeroInvariance
public import P.Consequences.D.DiagonalSlashTranslateIdentity
public import P.Consequences.H.HeckeTraceQExpansionSum
public import P.Consequences.F.FractionalPeriodFromDiagonalSlash
public import P.Consequences.F.FractionalPeriodKillsFirstCoefficient

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem modular_form_prime_congruence : LevelDivisibilityOfTrace := by
  intro hSetup M p f a e hp hf ha₁ hpe
  by_contra hpNotDvd6
  have hp₀ : p ≠ 0 := hp.ne_zero
  have hfM : ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := fun γ hγ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [strictPeriods_Gamma0]
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hHasSum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) :=
    fun τ ↦ by
      convert ModularForm.hasSum_qExpansion (f := f) one_pos hΓ τ using 3 with n
      exact (hf n).symm
  let D : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of, hp₀])
  let A : ℕ → GL (Fin 2) ℝ := fun j ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, (j : ℝ); 0, (p : ℝ)] (by simp [Matrix.det_fin_two_of, hp₀])
  have hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl
  have hA : ∀ j, (A j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := fun _ ↦ rfl
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpNotDvd6
  have hBezout : (p : ℤ) * Nat.gcdA p M + M * Nat.gcdB p M = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  let β : SL(2, ℤ) := ⟨!![1, Nat.gcdB p M; -(M : ℤ), p * Nat.gcdA p M], by
    rw [Matrix.det_fin_two_of]; linear_combination hBezout⟩
  have hβ₀ : β 0 0 = 1 := rfl
  have hβ₁ : β 1 0 = -M := rfl
  have hpDvd : (p : ℤ) ∣ β 1 1 := ⟨Nat.gcdA p M, rfl⟩
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] D with hgDef
  have hg : ∀ γ ∈ Gamma0 (p * M), g ∣[(2 : ℤ)] γ = g := slash_diag_invariant_gamma0_mul hD hfM
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = (e : ℂ) • (f : ℍ → ℂ) := by
    have hSlashShift : ∀ j : ℕ, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = (f : ℍ → ℂ) ∣[(2 : ℤ)] A j :=
      fun j ↦ slash_diag_mul_translate_eq_slash_upper β j hD (hA j) hβ₀ hβ₁ hpDvd hfM
    simp_rw [hSlashShift]
    funext τ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (hasSum_sum_slash_translates_eq_coeff_mul hp₀ hHasSum A hA τ).unique ?_
    simpa [hpe, mul_assoc] using (hHasSum τ).mul_left (e : ℂ)
  have hgInvariant : ∀ γ ∈ Gamma0 M, g ∣[(2 : ℤ)] γ = g := fun γ hγ ↦ by
    have h := hSetup M p g β hp hβ₀ hβ₁ hpDvd hg γ hγ
    rw [hsum, SlashAction.add_slash, ModularForm.SL_smul_slash, hfM γ hγ] at h
    exact add_right_cancel h
  obtain ⟨s, hs, hvadd⟩ := fractional_period_of_diagonal_slash hp hpNotDvd6 hD hfM hgInvariant
  have h₁ := first_coeff_zero_of_fractional_period hp f s hs hvadd
  rw [hf 1] at h₁
  exact ha₁ (by exact_mod_cast h₁)

end ArithmeticResults
