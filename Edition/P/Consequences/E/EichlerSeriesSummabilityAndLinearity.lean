/- Reading edition
Establishes summability for cusp form expansions, division by indices and positive
multiple subsequences, then proves integer linearity of Eichler integrals.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem hasIntegralQCoefficients.summable_q_series {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hf : hasIntegralQCoefficients f a)
    {q : ℂ} (hq : ‖q‖ < 1) : Summable fun n : ℕ => (a n : ℂ) * q ^ n := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hs := UpperHalfPlane.hasSum_qExpansion_of_norm_lt (f := f) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ) (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) hq
  simpa [hf _, smul_eq_mul] using hs.summable

theorem summable_div_index_q_series {a : ℕ → ℤ} {q : ℂ} (ha : Summable fun n : ℕ => (a n : ℂ) * q ^ n) :
    Summable fun n : ℕ => (a n : ℂ) / n * q ^ n := by
  refine Summable.of_norm_bounded ha.norm fun n => ?_
  rw [div_mul_eq_mul_div, norm_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine div_le_self (norm_nonneg _) ?_
    simpa using (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)

theorem summable_mul_index_q_series {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) {q : ℂ}
    (hq : ‖q‖ < 1) : Summable fun n : ℕ => (a (h * n) : ℂ) * q ^ n := by
  set r : ℝ := ‖q‖ ^ ((h : ℝ)⁻¹)
  have hrZeroCond : 0 ≤ r := Real.rpow_nonneg (norm_nonneg q) _
  have r1 : r < 1 := Real.rpow_lt_one (norm_nonneg q) hq (by positivity)
  have hRingAux : r ^ h = ‖q‖ := Real.rpow_inv_natCast_pow (norm_nonneg q) hh.ne'
  have hs : Summable fun n : ℕ => ‖(a n : ℂ) * (r : ℂ) ^ n‖ :=
    summable_norm_iff.mpr (ha r (by simpa [abs_of_nonneg hrZeroCond] using r1))
  have hs' := hs.comp_injective (mul_right_injective₀ hh.ne')
  refine Summable.of_norm (hs'.congr fun n => ?_)
  simp [norm_pow, pow_mul, hRingAux, abs_of_nonneg hrZeroCond]

theorem eichler_integral_linear_combination {b e : ℕ → ℤ}
    (hb : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (b n : ℂ) * q ^ n)
    (he : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (e n : ℂ) * q ^ n) (c d : ℤ) (τ : ℍ) :
    eichlerIntegral (fun n => c * b n - d * e n) τ = c * eichlerIntegral b τ - d * eichlerIntegral e τ := by
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hbStep := (summable_div_index_q_series (hb _ hq)).mul_left (c : ℂ)
  have isFormula_set_eq := (summable_div_index_q_series (he _ hq)).mul_left (d : ℂ)
  simp only [eichlerIntegral, eichlerQSeries]
  rw [← tsum_mul_left, ← tsum_mul_left, ← hbStep.tsum_sub isFormula_set_eq]
  congr 1
  ext n
  push_cast
  ring

end ArithmeticResults
