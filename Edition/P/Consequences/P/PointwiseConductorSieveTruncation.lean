/- Reading edition
Combines the exact divisor identity, support count, and weight bounds to control the
pointwise error from truncating the sieve at Y by an exceptional pair indicator.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem large_prime_conductor_pos (A B : ℤ) : 0 < conductorAwayFromTwoThree A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem model_conductor_pos (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    0 < conductorWithLocalExponents f A B := by
  have := large_prime_conductor_pos A B
  unfold conductorWithLocalExponents
  positivity

private theorem le_div_mul_iff_denominator_le {d N X : ℝ} (hd : 0 < d) (hN : 0 < N) :
    d ≤ d / N * X ↔ N ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_le_mul_iff_right₀ hd]

private theorem abs_sieve_summand_le_one (hB : SieveWeightBounds) (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ)
    (A B : ℤ) : |signedDiscriminantCutoff f X n A B| ≤ 1 := by
  have hs : |(signedWeight n A B : ℝ)| ≤ 1 := by exact_mod_cast (hB f n A B).1
  have hi : |realIndicator (((|discriminantForm A B| : ℤ) : ℝ) ≤ discriminantScale2 f n A B * X)| ≤ 1 := by
    unfold realIndicator; split_ifs <;> simp
  rw [signedDiscriminantCutoff, abs_mul]
  simpa using mul_le_mul hs hi (abs_nonneg _) zero_le_one

theorem truncation_from_sieve_identity : TruncationFromSieveIdentity := by
  intro hId hMatrixA hBAux f X Y hY A B hD
  set M := 36 * (discriminantForm A B).natAbs ^ 3
  set T := M.divisors.filter fun n => ¬ n ≤ ⌊Y⌋₊
  have hM : M ≠ 0 := by simp [M, hD]
  have hd : (0 : ℝ) < ((|discriminantForm A B| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hD
  have hN : (0 : ℝ) < conductorWithLocalExponents f A B := by exact_mod_cast model_conductor_pos f A B
  have hDistBound : ∑ n ∈ M.divisors, signedDiscriminantCutoff f X n A B =
      realIndicator (IsMinimalPair A B ∧ (conductorWithLocalExponents f A B : ℝ) ≤ X) := by
    refine (hId f A B hD fun v => realIndicator (((|discriminantForm A B| : ℤ) : ℝ) ≤ v * X)).trans ?_
    rw [le_div_mul_iff_denominator_le hd hN]
    by_cases hR : IsMinimalPair A B <;> by_cases hX : (conductorWithLocalExponents f A B : ℝ) ≤ X <;>
      simp [realIndicator, hR, hX]
  have hTruncEq : ∑ n ∈ M.divisors.filter (· ≤ ⌊Y⌋₊), signedDiscriminantCutoff f X n A B =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, signedDiscriminantCutoff f X n A B := by
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · obtain ⟨hn, hNormY⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hn, hNormY⟩
    · obtain ⟨hn1, hNormY⟩ := Finset.mem_Icc.1 hn
      have hs : signedWeight n A B = 0 := by
        by_contra hs
        exact hn' (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨(hMatrixA A B hD).1 n hn1 hs, hM⟩, hNormY⟩)
      simp [signedDiscriminantCutoff, hs]
  rw [← hDistBound, ← hTruncEq, ← Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊Y⌋₊),
    add_sub_cancel_left]
  by_cases htail : HasLargeSupportedIndex f X Y A B
  ·
    have h1 : realIndicator (HasLargeSupportedIndex f X Y A B) = 1 := by simp [realIndicator, htail]
    rw [h1, one_mul,
      ← Finset.sum_filter_of_ne (p := fun n => signedWeight n A B ≠ 0) fun n _ h hs => h (by
        simp [signedDiscriminantCutoff, hs])]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ => abs_sieve_summand_le_one hBAux f X n A B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.filter fun n => signedWeight n A B ≠ 0).card ≤
        (M.divisors.filter fun n => signedWeight n A B ≠ 0).card :=
      Finset.card_le_card fun n hn => by
        simp only [T, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    exact_mod_cast hcard.trans (hMatrixA A B hD).2
  ·
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · simp [realIndicator, htail]
    obtain ⟨-, hNormY⟩ := Finset.mem_filter.1 hn
    have hYPow : Y < n := (Nat.floor_lt (by linarith)).1 (not_le.1 hNormY)
    by_cases hs : signedWeight n A B = 0
    · simp [signedDiscriminantCutoff, hs]
    · have hle : ¬ ((|discriminantForm A B| : ℤ) : ℝ) ≤ discriminantScale2 f n A B * X := fun h =>
        htail ⟨hD, n, hYPow, hs, h⟩
      simp only [signedDiscriminantCutoff, realIndicator, hle, ↓reduceIte, mul_zero]

end ArithmeticResults.ConductorCount2
