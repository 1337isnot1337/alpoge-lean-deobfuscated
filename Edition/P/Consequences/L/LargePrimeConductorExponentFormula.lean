/- Reading edition
Combines Tate model existence, invariant scaling and p-adic divisibility to identify the
conductor exponent of locally primitive short models at primes at least five.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma short_curve_c4 (A B : ℤ) : (shortWeierstrassCurve A B).c₄ = -48 * A := by
  simp [shortWeierstrassCurve, c₄, b₂, b₄]
  ring

private lemma short_curve_c6 (A B : ℤ) : (shortWeierstrassCurve A B).c₆ = -864 * B := by
  simp [shortWeierstrassCurve, c₆, b₂, b₄, b₆]
  ring

private lemma short_curve_discriminant (A B : ℤ) : (shortWeierstrassCurve A B).Δ = -16 * discriminantForm A B := by
  simp [shortWeierstrassCurve, discriminantForm, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma norm_two_pow_mul_three_pow_eq_one (hp : 5 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact .mul_right (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)))
    (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_three).2 (by omega)))

private lemma norm_le_inv_of_lt_one {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)

private lemma padic_pow_dvd_of_norm_le {x : ℤ_[p]} {n : ℕ} (hx : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg,
    zpow_natCast, ← inv_pow]

private lemma int_pow_dvd_of_norm_le {k : ℤ} {n : ℕ} (hk : ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ k := by
  rwa [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow]

private lemma exists_model_invariant_scale {A B : ℤ} {W : WeierstrassCurve ℤ_[p]}
    (hW : IsModelOf2 W ((shortWeierstrassCurve A B).baseChange ℚ_[p])) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (W.c₄ : ℚ_[p]) = u ^ 4 * (-48 * A) ∧
      (W.c₆ : ℚ_[p]) = u ^ 6 * (-864 * B) ∧ (W.Δ : ℚ_[p]) = u ^ 12 * (-16 * discriminantForm A B) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨_, (C.u⁻¹).ne_zero, ?_, ?_, ?_⟩
  · have h := congrArg c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, short_curve_c4] at h
    simpa using h.symm
  · have h := congrArg c₆ hC
    rw [variableChange_c₆, baseChange, baseChange, map_c₆, map_c₆, short_curve_c6] at h
    simpa using h.symm
  · have h := congrArg Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, short_curve_discriminant] at h
    simpa using h.symm

private lemma large_prime_tate_component_formula (hLargePrime : LargePrimeTateInvariantFormulas) (hp : 5 ≤ p) {A B : ℤ}
    (hReductionBound : IsLocallyFourthSixthPrimitive p A B) (hD : discriminantForm A B ≠ 0) {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbol2} (hW : IsModelOf2 W ((shortWeierstrassCurve A B).baseChange ℚ_[p]))
    (hκ : IsTateForm2 W κ) : largePrimeConductorExponent p A B + κ.componentCount2 = W.Δ.valuation + 1 := by
  obtain ⟨u, hu, hc₄, hC6, hΔ⟩ := exists_model_invariant_scale hW
  have hIsUnit2 : W.Δ ≠ 0 := fun h ↦ by simp [h, hu, hD] at hΔ
  have hNormFortyEight : ‖(48 : ℚ_[p])‖ = 1 := by simpa using norm_two_pow_mul_three_pow_eq_one hp 4 1
  have hNorm864 : ‖(864 : ℚ_[p])‖ = 1 := by simpa using norm_two_pow_mul_three_pow_eq_one hp 5 3
  have hNorm16 : ‖(16 : ℚ_[p])‖ = 1 := by simpa using norm_two_pow_mul_three_pow_eq_one hp 4 0
  have hNormC4_2 : ‖(W.c₄ : ℚ_[p])‖ = ‖u‖ ^ 4 * ‖(A : ℚ_[p])‖ := by simp [hc₄, hNormFortyEight]
  have hNormC6_2 : ‖(W.c₆ : ℚ_[p])‖ = ‖u‖ ^ 6 * ‖(B : ℚ_[p])‖ := by simp [hC6, hNorm864]
  have hDelta17 : ‖(W.Δ : ℚ_[p])‖ = ‖u‖ ^ 12 * ‖(discriminantForm A B : ℚ_[p])‖ := by simp [hΔ, hNorm16]
  obtain ⟨-, h₀, h₁, h₂⟩ := hLargePrime p hp W κ hIsUnit2 hκ
  rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
  · have hu' := norm_le_inv_of_lt_one hlt
    refine absurd ⟨padic_pow_dvd_of_norm_le ?_, padic_pow_dvd_of_norm_le ?_⟩ (hLargePrime p hp W κ hIsUnit2 hκ).1
    · rw [hNormC4_2]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one A)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 4)
    · rw [hDelta17]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 12)
  · have hPowAux3 : (p : ℤ_[p]) ∣ W.Δ ↔ (p : ℤ) ∣ discriminantForm A B := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, hDelta17, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have hDvdC4 : (p : ℤ_[p]) ∣ W.c₄ ↔ (p : ℤ) ∣ A := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, hNormC4_2, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h₅ : ¬ p < 5 := by omega
    simp only [largePrimeConductorExponent, h₅, ↓reduceIte]
    split_ifs with hDCondition hAMem
    · exact h₂ (hPowAux3.2 hDCondition) (hDvdC4.2 hAMem)
    · exact h₁ (hPowAux3.2 hDCondition) (mt hDvdC4.1 hAMem)
    · exact (zero_add _).trans (h₀ (mt hPowAux3.1 hDCondition))
  · have hu' : ‖u⁻¹‖ ≤ (p : ℝ)⁻¹ :=
      norm_le_inv_of_lt_one (by simpa using inv_lt_one_of_one_lt₀ hgt)
    have hbound {x : ℚ_[p]} {y : ℤ} {n : ℕ} (hx : ‖x‖ ≤ 1) (h : ‖x‖ = ‖u‖ ^ n * ‖(y : ℚ_[p])‖) :
        ‖(y : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
      have : ‖(y : ℚ_[p])‖ = ‖u⁻¹‖ ^ n * ‖x‖ := by
        rw [h, norm_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
      rw [this]
      exact (mul_le_of_le_one_right (by positivity) hx).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' n)
    exact (hReductionBound ⟨int_pow_dvd_of_norm_le (hbound (PadicInt.norm_le_one W.c₄) hNormC4_2),
      int_pow_dvd_of_norm_le (hbound (PadicInt.norm_le_one W.c₆) hNormC6_2)⟩).elim

theorem large_prime_exponent_of_tate_models : ExponentFormulaFromTateForms := by
  intro hSmallPrime hLargePrime p hp hFifth A B hReductionBound hD
  have : Fact p.Prime := ⟨hp⟩
  have key {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol2} :=
    large_prime_tate_component_formula (W := W) (κ := κ) hLargePrime hFifth hReductionBound hD
  have hE : ((shortWeierstrassCurve A B).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, short_curve_discriminant]
    simpa using hD
  obtain ⟨W, κ, hW, hκ⟩ := hSmallPrime p _ hE
  have hmem : largePrimeConductorExponent p A B ∈ importedOggValues ((shortWeierstrassCurve A B).baseChange ℚ_[p]) :=
    ⟨W, κ, hW, hκ, key hW hκ⟩
  obtain ⟨W', κ', hW', hκ', hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  simp only [shortLocalConductorExponent, hp, ↓reduceDIte]
  exact Nat.add_right_cancel (hf.trans (key hW' hκ').symm)

end ArithmeticResults.ConductorCount2
