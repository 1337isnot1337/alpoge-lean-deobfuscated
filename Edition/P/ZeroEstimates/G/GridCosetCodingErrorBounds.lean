/- Reading edition
Bounds grid-coset coding error expressions in both the nondegenerate large-grid regime and
the small-grid regime where the unified upper bound exceeds one.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
namespace GridCosetCoding

theorem floor_ceil_error_le {c R normRoot N : ℝ} {d Ω t q modulus8 : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (hNormOne7 : 1 ≤ normRoot)
    (hN : 0 < N) (ht : c * normRoot ≤ t) (ht' : (t : ℝ) < c * normRoot + 1) (hCard11 : 2 * t < Ω) (hq : 0 < q)
    (hModPos2 : 0 < modulus8) :
    (d : ℝ) * ⌊c ^ 3 * R * modulus8⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / modulus8 +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * modulus8 / q + R * ((Ω : ℝ) + normRoot) / modulus8 + normRoot / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hRPos : (0 : ℝ) < R := by linarith
  have hParamNonneg : (0 : ℝ) < normRoot := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hMatched2 : (0 : ℝ) < modulus8 := by exact_mod_cast hModPos2
  have hTwiceTLtOmega : (2 : ℝ) * t < Ω := by exact_mod_cast hCard11
  have hTNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hOmegaPos3 : (0 : ℝ) < Ω := by linarith
  have hCFourthLeFifth : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have hCSqLeFifth : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have hcPow : (0 : ℝ) < c ^ 5 := pow_pos hc0 5
  have hSizeBound15 : 1 ≤ c * normRoot := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * modulus8⌋₊ / q ≤ 10 * c ^ 5 * (R * modulus8 / q) := by
    rw [show 10 * c ^ 5 * (R * modulus8 / q) = 10 * c ^ 5 * (R * modulus8) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * modulus8⌋₊ : ℝ) ≤ c ^ 3 * R * modulus8 := Nat.floor_le (by positivity)
    have hRProductPos : (0 : ℝ) < R * modulus8 := mul_pos hRPos hMatched2
    calc (d : ℝ) * ⌊c ^ 3 * R * modulus8⌋₊ ≤ c * (c ^ 3 * R * modulus8) :=
          mul_le_mul hd hfl (Nat.cast_nonneg _) hc0.le
      _ = c ^ 4 * (R * modulus8) := by ring
      _ ≤ 10 * c ^ 5 * (R * modulus8) := mul_le_mul_of_nonneg_right (by linarith) hRProductPos.le
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / modulus8 ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + normRoot) / modulus8) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + normRoot) / modulus8) = 10 * c ^ 5 * R * ((Ω : ℝ) + normRoot) / modulus8 by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * normRoot) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hOmegaPos3.le]
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * normRoot) := by positivity
    calc 2 * c ^ 4 * R * ((Ω : ℝ) + t + 1) ≤ 2 * c ^ 4 * R * (c * (Ω + 3 * normRoot)) := by gcongr
      _ = 2 * c ^ 5 * R * (Ω + 3 * normRoot) := by ring
      _ ≤ 10 * c ^ 5 * R * ((Ω : ℝ) + normRoot) := by nlinarith [hB]
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (normRoot / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      rw [eq_div_iff hpos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have hPowRatioEq : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have hNegTwoLeNegRatio : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow hNegTwoLeNegRatio d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := hPowRatioEq.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * normRoot / Ω := by
      rw [le_div_iff₀ hOmegaPos3]
      have hc1 : c * 1 ≤ c * (c * normRoot) := mul_le_mul_of_nonneg_left hSizeBound15 hc0.le
      have hct : c * t ≤ c * (c * normRoot + 1) := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := mul_le_mul hd h4 (by positivity) hc0.le
        _ ≤ 8 * c ^ 2 * normRoot := by nlinarith
    have hfin : 8 * c ^ 2 * normRoot / Ω ≤ 10 * c ^ 5 * (normRoot / Ω) := by
      rw [show 10 * c ^ 5 * (normRoot / Ω) = 10 * c ^ 5 * normRoot / Ω by ring]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_right hCSqLeFifth hParamNonneg.le]
    linarith
  calc _ ≤ 10 * c ^ 5 * (R * modulus8 / q) + 10 * c ^ 5 * (R * ((Ω : ℝ) + normRoot) / modulus8) +
        10 * c ^ 5 * (normRoot / Ω) := by linarith
    _ = _ := by ring

theorem one_le_grid_bound_of_le_two_mul_t {c R normRoot : ℝ} {Ω t q modulus8 : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (hNormOne7 : 1 ≤ normRoot)
    (ht' : (t : ℝ) < c * normRoot + 1) (hPos22 : 1 ≤ Ω) (hCard11 : Ω ≤ 2 * t) (hq : 0 < q) (hModPos2 : 0 < modulus8) :
    1 ≤ 10 * c ^ 5 * (R * modulus8 / q + R * ((Ω : ℝ) + normRoot) / modulus8 + normRoot / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hParamNonneg : (0 : ℝ) < normRoot := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hMatched2 : (0 : ℝ) < modulus8 := by exact_mod_cast hModPos2
  have hOmegaPos3 : (0 : ℝ) < Ω := by exact_mod_cast hPos22
  have hOmegaLeTwiceT : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast hCard11
  have hSizeBound15 : 1 ≤ c * normRoot := by nlinarith
  have hcPow : c ≤ c ^ 5 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by norm_num)
  have hCMulParamLeFifthMul : c * normRoot ≤ c ^ 5 * normRoot := mul_le_mul_of_nonneg_right hcPow hParamNonneg.le
  have hOmegaLeTenCFifthMul : (Ω : ℝ) ≤ 10 * c ^ 5 * normRoot := by linarith
  have hOneLeScaledRatio : 1 ≤ 10 * c ^ 5 * (normRoot / Ω) := by
    rw [show 10 * c ^ 5 * (normRoot / Ω) = 10 * c ^ 5 * normRoot / Ω by ring, le_div_iff₀ hOmegaPos3]
    linarith
  have hA : (0 : ℝ) ≤ R * modulus8 / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + normRoot) / modulus8 := by positivity
  calc (1 : ℝ) ≤ 10 * c ^ 5 * (normRoot / Ω) := hOneLeScaledRatio
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end GridCosetCoding
end ZeroEstimates.Field
