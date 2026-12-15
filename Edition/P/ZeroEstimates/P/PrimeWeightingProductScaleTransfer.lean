/- Reading edition
Transfers a uniform box bound on a prime weighting at scale Y with parameter ζ ≤ 1 to a
composite modulus Y N' under growth constraints on S, Y, N', and n.
-/

module
public import P.ZeroEstimates.M.MixedRadixLiftAndIndependentResidues
public import P.ZeroEstimates.B.BranchConfigurationsAndEnergyInputs
public import P.ZeroEstimates.N.NondegeneratePairEquivalence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem uniformBoxBound_product_scale {ω : PrimeWeights2} {S ζ : ℝ} {n Y N' : ℕ} [NeZero (Y * N')] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hS : 1 ≤ S) (hYLower6 : S ^ 5 ≤ (Y : ℝ)) (hUniformBound21 : ω.InDyadicRange Y ζ) (hζ : ζ ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    shearCompatiblePair ω S n (integerDigitPair Y N') (Y * N') Y := by
  have hYPos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hTwoLeY : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := exists_nondegenerate_packed hY hN (N' := N')
    exact ⟨X, hX, by simp [integerDigitPair, hXe]⟩
  · obtain ⟨g, hg₁, hg₂⟩ := exists_rename_digit_shift hY hN (N' := N')
    exact ⟨g, by simpa [integerDigitPair] using hg₁, by simpa [integerDigitPair] using hg₂⟩
  · intro P hP
    obtain ⟨hPLower, hPUpper⟩ := hUniformBound21 P hP
    have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
    have hPPos : 0 < (P : ℕ) := P.2.pos
    refine ⟨?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    ·
      have hPPowLe : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hP2 n
      have hOneLeTwiceY : (1 : ℝ) ≤ 2 * Y := by linarith
      have hCastYMulN : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
      have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := hCastYMulN ▸ hq
      have hNPos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
      have hPowProductLeYN : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
      have hmN : (P : ℕ) ^ n ≤ N' := by
        have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Y : ℝ) ≤ 2 * Y := by linarith
            _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ hOneLeTwiceY (by norm_num)
        have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
          have := h1.trans hPowProductLeYN
          nlinarith
        exact_mod_cast hPPowLe.trans h2
      obtain ⟨E₁, E₂, hU, hI, he₁, he₂⟩ := exists_independent_reductions_close (m := (P : ℕ) ^ n) hY hN
        (Nat.one_le_pow _ _ hPPos) hmN (N' := N')
      have hTwicePPowDivLe : 2 * (((P : ℕ) ^ n : ℕ) : ℝ) / N' ≤ tau2 S := by
        have hSPowTwentyLeYPowFive : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
          calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
            _ = (S ^ 5) ^ 5 := by ring
            _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hYLower6 5
        have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
          have hTwiceYPowSixEq : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
          rw [hTwiceYPowSixEq] at hPowProductLeYN
          nlinarith [pow_pos hYPos 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
        rw [tau2, div_le_iff₀ hNPos]
        push_cast
        rw [inv_pow]
        calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
          _ ≤ (S ^ 20)⁻¹ * N' := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left hSPowTwentyLeYPowFive (by positivity)
              _ ≤ N' := hA
      refine ⟨![E₁, E₂], ⟨nondegenerate_vec_iff_pair.2 hU, ?_⟩, by simpa [integerDigitPair] using hI⟩
      intro α
      fin_cases α
      · simpa [integerDigitPair] using he₁.trans (by exact_mod_cast hTwicePPowDivLe)
      · simpa [integerDigitPair] using he₂.trans (by exact_mod_cast hTwicePPowDivLe)

end ZeroEstimates
