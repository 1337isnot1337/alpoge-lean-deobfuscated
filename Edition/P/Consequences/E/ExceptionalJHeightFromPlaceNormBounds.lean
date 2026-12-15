/- Reading edition
Combines the conductor height estimate with bounds on the field discriminant and the
product of exceptional place norms to obtain a uniform j-height bound.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma log_conductor_two_support_le_sum (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp2 v W ≤ 1) :
    logConductorTwoSupport W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logConductorTwoSupport
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v hvSupport ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra hContra16
    have h2 : condExp2 v W ≠ 2 := by have := hS v hContra16; omega
    simp [Function.mem_support, h2] at hvSupport

private lemma log_nat_le_of_le_two_pow {n g : ℕ} (h : n ≤ 2 ^ g) : log n ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc log n ≤ log ((2 : ℝ) ^ g) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)
    _ = g * log 2 := by rw [Real.log_pow]
    _ ≤ g * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = g := mul_one _

private lemma normalized_log_norm_sum_le (S : Finset (HeightOneSpectrum (𝓞 F))) {g : ℕ}
    (hS : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g) :
    (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ g := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hsum : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ g := by
    rw [← Real.log_prod fun v _ ↦ by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
    exact_mod_cast log_nat_le_of_le_two_pow hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma one_add_log_discr_le_of_abs_bound {g : ℕ} (h : (discr F).natAbs ≤ 2 ^ g) :
    1 + log |(discr F : ℝ)| ≤ g + 1 := by
  have := log_nat_le_of_le_two_pow h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  linarith

theorem exceptional_height_of_conductor_bound : ExceptionalHeightFromConductorBound := by
  intro A hA F _ _ S g ⟨hD, hS⟩ j ⟨W, p, hΔ, hj, hWHeight, hp, hComboSwap, hPowLe⟩
  subst hj
  have h := hA F W p hΔ hp hComboSwap hPowLe
  have ha := (log_conductor_two_support_le_sum W S hWHeight).trans (normalized_log_norm_sum_le S hS)
  have hl := one_add_log_discr_le_of_abs_bound hD
  have hB : (0 : ℝ) ≤ exceptionalJHeightConstant A (finrank ℚ F) := Nat.cast_nonneg _
  unfold linearHeightBound
  push_cast
  nlinarith

end ArithmeticResults.EllipticArithmetic
