/- Reading edition
Bounds primes p where the mod-p Galois image of a non-CM elliptic curve misses SL2 by
10^700(degree+h(j))^120. It handles small primes directly and converts a scale bound
otherwise.
-/

import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

namespace ArithmeticResults.EllipticTorsionTheory

open StatementData Real Module

namespace ExceptionalPrimeBound

private lemma ht_nonneg4 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma prime_le_from_scale {p D d : ℕ} {h : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hD : D ≤ 4320 * d)
    (hh : 0 ≤ h) (hs : (p : ℝ) ≤ torsionHeightBound D h p ^ 30) : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + h) ^ 120 := by
  set x : ℝ := (d : ℝ) + h with hxDef
  have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 60) with hqDef2
  have hqNonneg : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hOneLeQ : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have hPowSixty : q ^ 60 = (p : ℝ) := by
    rw [hqDef2, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hLogPEq : Real.log p = 60 * Real.log q := by
    rw [← hPowSixty, Real.log_pow]
    norm_num
  have hLogQLe : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogPNonneg : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hOneAddLogPLe : 1 + Real.log p ≤ 60 * q := by linarith
  have hD' : (D : ℝ) ≤ 4320 * d := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdx : (d : ℝ) * (h + 1) ≤ x ^ 2 := by nlinarith
  have hdl : (d : ℝ) * Real.log p ≤ x ^ 2 * Real.log p :=
    mul_le_mul_of_nonneg_right (by nlinarith) hLogPNonneg
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hOneLeSqMulQ : 1 ≤ x ^ 2 * q := one_le_mul_of_one_le_of_one_le hx2 hOneLeQ
  have hint : 0 ≤ h + Real.log p + 1 := by linarith
  have hS0 : 0 ≤ torsionHeightBound D h p := by
    unfold torsionHeightBound
    have : 0 ≤ (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) := by positivity
    linarith
  have hS : torsionHeightBound D h p ≤ 10 ^ 10 * x ^ 2 * q := by
    unfold torsionHeightBound
    have h1 : (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) ≤ 10 ^ 4 * (4320 * d) * (h + Real.log p + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hint
    have h2 : (d : ℝ) * (h + Real.log p + 1) ≤ x ^ 2 * (1 + Real.log p) := by nlinarith
    have h3 : x ^ 2 * (1 + Real.log p) ≤ x ^ 2 * (60 * q) :=
      mul_le_mul_of_nonneg_left hOneAddLogPLe (by positivity)
    nlinarith
  set B : ℝ := 10 ^ 10 * x ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hPowMulLe : q ^ 30 * q ^ 30 ≤ B ^ 30 * q ^ 30 := by
    calc q ^ 30 * q ^ 30 = (p : ℝ) := by rw [← hPowSixty]; ring
      _ ≤ torsionHeightBound D h p ^ 30 := hs
      _ ≤ (B * q) ^ 30 := pow_le_pow_left₀ hS0 hS 30
      _ = B ^ 30 * q ^ 30 := by ring
  have hqPowThirtyLe : q ^ 30 ≤ B ^ 30 := le_of_mul_le_mul_right hPowMulLe (by positivity)
  have hqLeB : q ≤ B := (pow_le_pow_iff_left₀ hqNonneg hB0 (by norm_num)).1 hqPowThirtyLe
  calc (p : ℝ) = q ^ 60 := hPowSixty.symm
    _ ≤ B ^ 60 := pow_le_pow_left₀ hqNonneg hqLeB 60
    _ = (10 : ℝ) ^ (10 * 60) * x ^ (2 * 60) := by rw [hB, mul_pow, pow_mul, pow_mul]
    _ ≤ 10 ^ 700 * x ^ 120 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

private lemma natCast_ten_pow : ((10 ^ 700 : ℕ) : ℝ) = (10 : ℝ) ^ 700 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma small_prime_bound {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p < 5) : (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv2 W)) ^ 120 := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hx : (1 : ℝ) ≤ (finrank ℚ F + ht (jInv2 W)) ^ 120 := one_le_pow₀ (by linarith [ht_nonneg4 (jInv2 W)])
  have hpLeFour : (p : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hp
  have hFourLePow : (4 : ℝ) ≤ 10 ^ 700 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  rw [natCast_ten_pow]
  calc (p : ℝ) ≤ 10 ^ 700 * 1 := by rw [mul_one]; exact hpLeFour.trans hFourLePow
    _ ≤ 10 ^ 700 * (finrank ℚ F + ht (jInv2 W)) ^ 120 :=
      mul_le_mul_of_nonneg_left hx (by positivity)

private lemma prime_bound_nonsurjective (hM : ExceptionalTorsionDataExists) (hE : CompatibleTorsionPrimeBound) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hNoCM4 : NoComplexMultiplication W) (hp : p.Prime)
    (hNotSurj2 : ¬ GaloisImageContainsSL W p) :
    (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv2 W)) ^ 120 := by
  by_cases h5 : 5 ≤ p
  · have := Fact.mk hp
    obtain ⟨L, hL, j, Λ, A, hASpec, hHeight, hReductionBound, hmul, hUpper, hGalois⟩ := hM F W p hΔ hNoCM4 h5 hNotSurj2
    have hs := hE p L j Λ A hReductionBound hmul hUpper hGalois
    rw [hHeight] at hs
    rw [natCast_ten_pow]
    exact prime_le_from_scale hp.one_lt.le Module.finrank_pos hASpec (ht_nonneg4 _) hs
  · exact small_prime_bound W (by omega)

end ExceptionalPrimeBound

open ExceptionalPrimeBound in
theorem exceptional_prime_bound : ExceptionalPrimeBound := by
  intro hM hE hN
  refine ⟨fun F _ _ W p hΔ hNoCM4 hp hNotSurj2 => prime_bound_nonsurjective hM hE W hΔ hNoCM4 hp hNotSurj2, ?_⟩
  intro F _ _ W p hΔ hNoCM4 hp hns
  by_cases h5 : 5 ≤ p
  · exact prime_bound_nonsurjective hM hE W hΔ hNoCM4 hp (hN F W p hp h5 hns)
  · exact small_prime_bound W (by omega)

end ArithmeticResults.EllipticTorsionTheory
