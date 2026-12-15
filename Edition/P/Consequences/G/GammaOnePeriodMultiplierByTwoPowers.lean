/- Reading edition
Uses modular differences of coefficient subsequences indexed by powers of two and a
sixth-power subgroup condition to obtain a Γ1 period multiplier at most 60.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.G.GammaZeroSixthPowerLevelDoubling
public import P.Consequences.Q.QSeriesSubsequenceAveraging
public import P.Consequences.T.TranslateSumCocycleDecomposition

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private theorem modular_diff_linear_combination {b e : ℕ → ℤ}
    (hb : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (b n : ℂ) * q ^ n)
    (he : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (e n : ℂ) * q ^ n) (c d : ℤ) (γ : SL(2, ℤ))
    (τ : ℍ) : transformationDifference (eichlerIntegral fun n => c * b n - d * e n) γ τ =
      c * transformationDifference (eichlerIntegral b) γ τ - d * transformationDifference (eichlerIntegral e) γ τ := by
  simp only [transformationDifference, eichler_integral_linear_combination hb he]
  ring

private theorem modular_diff_two_pow_subsequence (hU : PrimePowerCosetPermutation) {a : ℕ → ℤ} {M N : ℕ}
    (k : ℕ) (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, transformationDifference (eichlerIntegral a) γ τ = transformationDifference (eichlerIntegral a) γ τ')
    (hMN : M ∣ N) (hTwoPowBound : 2 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ, transformationDifference (eichlerIntegral fun n => a (2 ^ k * n)) γ τ =
      2 ^ k * transformationDifference (eichlerIntegral a) γ τ + transformationDifference (eichlerIntegral a) g τ := by
  obtain ⟨ρ, δ, hδ⟩ := hU N 2 k Nat.prime_two hTwoPowBound γ hγ
  have hh : 0 < 2 ^ k := by positivity
  obtain ⟨g, hg, hgTau⟩ := sum_translates_cocycle_decomposition (Φ := eichlerIntegral a) (h := 2 ^ k) hh hMN hΦ hγ
    ρ δ fun i => ⟨(hδ i).1, by push_cast; exact (hδ i).2⟩
  refine ⟨g, hg, fun τ => ?_⟩
  have h := hgTau τ
  rw [sum_shifted_qseries_eq_coeff_subseq ha hh, sum_shifted_qseries_eq_coeff_subseq ha hh] at h
  push_cast at h
  exact h

private theorem period_multiplier_of_sixth_powers {a : ℕ → ℤ} {M N : ℕ}
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, transformationDifference (eichlerIntegral a) γ τ = transformationDifference (eichlerIntegral a) γ τ')
    (hValueEq8 : ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N) (k : ℤ) (hkBound5 : 1 ≤ k) (hk : 6 * k ≤ 60)
    (H : ∀ γ ∈ Gamma0 N, ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      k * transformationDifference (eichlerIntegral a) γ τ = transformationDifference (eichlerIntegral a) g τ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧ ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
      m * (eichlerIntegral a (γ • τ) - eichlerIntegral a τ) = eichlerIntegral a (γ' • τ) - eichlerIntegral a τ := by
  refine ⟨(6 * k).toNat, by omega, by omega, fun γ hγ => ?_⟩
  obtain ⟨g, hg, hgTau⟩ := H _ (hValueEq8 γ hγ)
  refine ⟨g, hg, fun τ => ?_⟩
  have h6 := transformationDifference_zpow hΦ hγ 6 τ
  rw [zpow_ofNat] at h6
  have hm : (((6 * k).toNat : ℕ) : ℂ) = ((6 * k : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  change _ * transformationDifference (eichlerIntegral a) γ τ = transformationDifference (eichlerIntegral a) g τ
  rw [← hgTau τ, h6, hm]
  push_cast
  ring

theorem gamma1_multiplier_of_two_power_data : PeriodReductionOfCosetPermutation := by
  intro hE hU hH W M f a hM hENondeg hC
  have ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n :=
    fun q hq => hC.summable_q_series hq
  have hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, transformationDifference (eichlerIntegral a) γ τ = transformationDifference (eichlerIntegral a) γ τ' :=
    fun γ hγ τ τ' => (hE M f a hM hC).2.2.1 γ hγ τ τ'
  have hΓ : Gamma1 M ≤ Gamma0 M := Gamma1_in_Gamma0 M
  obtain ⟨N, hMN, hTwoPowBound, hValueEq8⟩ : ∃ N : ℕ, M ∣ N ∧ 2 ∣ N ∧ ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N := by
    rcases Nat.even_or_odd M with hRealization | hodd
    · exact ⟨M, dvd_rfl, even_iff_two_dvd.mp hRealization, fun γ hγ => Subgroup.pow_mem _ hγ 6⟩
    · exact ⟨2 * M, dvd_mul_left M 2, dvd_mul_right 2 M, fun γ hγ => pow_six_mem_gamma0_two_mul hodd hγ⟩
  have hTwoPrime := fun n => hENondeg.2.2 2 n Nat.prime_two
  have haAux6 := fun q (hq : ‖q‖ < 1) => summable_mul_index_q_series ha (h := 2 ^ 1) (by norm_num) hq
  set t := primeTrace W 2 with ht
  by_cases hb : (2 : ℤ) ∣ W.Δ
  ·
    have htLower : t ^ 2 ≤ 1 := by
      have := (hH W 2 Nat.prime_two).2 (by exact_mod_cast hb)
      rw [← ht] at this
      rw [this]
      split_ifs <;> norm_num
    have htBound5 : -1 ≤ t ∧ t ≤ 1 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -2 by omega]
      · nlinarith [show 2 ≤ t by omega]
    have hCoeffBound : (fun n => a (2 ^ 1 * n)) = fun n => t * a n - 0 * a n := by
      funext n
      rw [pow_one, hTwoPrime n]
      simp [goodReductionIndicator, hb]
    refine period_multiplier_of_sixth_powers hΦ hValueEq8 (2 - t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g, hg, hgTau⟩ := modular_diff_two_pow_subsequence hU 1 ha hΦ hMN hTwoPowBound hγ
    refine ⟨g⁻¹, inv_mem hg, fun τ => ?_⟩
    have h := hgTau τ
    rw [hCoeffBound, modular_diff_linear_combination ha ha] at h
    have hinv := transformationDifference_zpow hΦ (hΓ hg) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [hinv]
    push_cast at h ⊢
    linear_combination -h
  ·
    have hEight3 : t ^ 2 ≤ 8 := by
      have := (hH W 2 Nat.prime_two).1 (by exact_mod_cast hb)
      rw [← ht] at this
      push_cast at this
      linarith
    have htBound5 : -2 ≤ t ∧ t ≤ 2 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -3 by omega]
      · nlinarith [show 3 ≤ t by omega]
    have hCoeffBound : (fun n => a (2 ^ 2 * n)) = fun n => t * a (2 ^ 1 * n) - 2 * a n := by
      funext n
      have h4 : 2 ^ 2 * n = 2 * (2 * n) := by ring
      rw [h4, hTwoPrime (2 * n), pow_one]
      simp [goodReductionIndicator, hb]
    refine period_multiplier_of_sixth_powers hΦ hValueEq8 (6 - 2 * t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g₂, hg₂, hSubseq1⟩ := modular_diff_two_pow_subsequence hU 1 ha hΦ hMN hTwoPowBound hγ
    obtain ⟨g₄, hg₄, hSubseq2⟩ := modular_diff_two_pow_subsequence hU 2 ha hΦ hMN hTwoPowBound hγ
    refine ⟨g₂ ^ t * g₄⁻¹, mul_mem (zpow_mem hg₂ t) (inv_mem hg₄), fun τ => ?_⟩
    have h2 := hSubseq1 τ
    have h4 := hSubseq2 τ
    rw [hCoeffBound, modular_diff_linear_combination haAux6 ha, h2] at h4
    have hinv := transformationDifference_zpow hΦ (hΓ hg₄) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [transformationDifference_mul hΦ (hΓ (zpow_mem hg₂ t)), transformationDifference_zpow hΦ (hΓ hg₂), hinv]
    push_cast at h4 ⊢
    linear_combination -h4

end ArithmeticResults
