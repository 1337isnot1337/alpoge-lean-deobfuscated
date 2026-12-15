/- Reading edition
Combines height and conductor estimates to bound primes where the Galois image of a non-CM
elliptic curve fails to contain SL2.
-/

module
public import P.Consequences.T.TorsionLineStabilityAndImageThresholds
public import P.Consequences.T.TorsionImagesAndCartanEigenlines

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module Height

private theorem log_height_one_two_le (F : Type) [Field F] [NumberField F] :
    logHeight₁ (2 : F) ≤ finrank ℚ F * log 2 := by
  have h := logHeight₁_add_le (1 : F) 1
  rw [totalWeight_eq_finrank, one_add_one_eq_two] at h
  simpa using h

private theorem log_height_one_three_le (F : Type) [Field F] [NumberField F] :
    logHeight₁ (3 : F) ≤ 2 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_add_le (2 : F) 1
  rw [totalWeight_eq_finrank, show (2 : F) + 1 = 3 by norm_num] at h
  have h2 := log_height_one_two_le F
  simp only [logHeight₁_one, add_zero] at h
  linarith

private theorem logHeight_1728_le (F : Type) [Field F] [NumberField F] :
    logHeight₁ (1728 : F) ≤ 12 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_mul_le ((2 : F) ^ 6) ((3 : F) ^ 3)
  rw [show (2 : F) ^ 6 * 3 ^ 3 = 1728 by norm_num, logHeight₁_pow, logHeight₁_pow] at h
  have h2 := log_height_one_two_le F
  have h3 := log_height_one_three_le F
  push_cast at h
  linarith

private theorem height_le_height_div_1728_add_nine {F : Type} [Field F] [NumberField F] (x : F) :
    ht x ≤ ht (x / 1728) + 9 := by
  have h1728Ne : (1728 : F) ≠ 0 := by norm_num
  have h := logHeight₁_mul_le (x / 1728) 1728
  rw [div_mul_cancel₀ x h1728Ne] at h
  have h1 := logHeight_1728_le F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_two_lt_d9
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

private theorem height_le_nine_of_div_1728 {F : Type} [Field F] [NumberField F] (x : F)
    (hx : x / 1728 = 0 ∨ x / 1728 = 1) : ht x ≤ 9 := by
  have h := height_le_height_div_1728_add_nine x
  rcases hx with hx | hx <;> rw [hx] at h <;> simpa [ht] using h

private theorem bound_of_log_power_inequality (c γ : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (h : x ≤ c * 2 ^ γ * log x ^ (21 * γ)) :
    x ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · subst hγ
    simp only [pow_zero, mul_one, Nat.mul_zero] at h ⊢
    nlinarith
  have hn : (0 : ℝ) < 42 * γ := by positivity
  have hLogNonneg : 0 ≤ log x := Real.log_nonneg hx
  have hLogLe81 : log x ≤ 42 * γ * x ^ (1 / (42 * γ : ℝ)) := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x)
      (by positivity : (0 : ℝ) < 1 / (42 * γ))
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have hRpowSqrt : (x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) = √x := by
    rw [← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
    ring
  have hLogPowLe7 : log x ^ (21 * γ) ≤ (42 * γ : ℝ) ^ (21 * γ) * √x := by
    calc log x ^ (21 * γ) ≤ (42 * γ * x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) := by gcongr
      _ = (42 * γ : ℝ) ^ (21 * γ) * √x := by rw [mul_pow, hRpowSqrt]
  set K : ℝ := c * 2 ^ γ * (42 * γ) ^ (21 * γ) with hK
  have hxK : x ≤ K * √x := by
    calc x ≤ c * 2 ^ γ * log x ^ (21 * γ) := h
      _ ≤ c * 2 ^ γ * ((42 * γ : ℝ) ^ (21 * γ) * √x) := by gcongr
      _ = K * √x := by rw [hK]; ring
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
  have hsK : √x ≤ K := by nlinarith
  calc x = √x ^ 2 := by rw [sq, hsq]
    _ ≤ K ^ 2 := by gcongr


private theorem large_exceptional_prime_real_bound (hS : SmallJHeightOrRadicalOfSmallImage) (c γ d : ℕ) (A : ℝ)
    (hE : ExceptionalPrimePolynomialBound c γ) (hA : FieldInequalityAt d (1 / 100) A) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (hNoCM5 : NoComplexMultiplication W)
    (hp : p.Prime) (hT : hugePrimeThreshold ≤ p) (hDegLt20 : 720 * finrank ℚ F < p)
    (hNotSL : ¬ GaloisImageContainsSL W p) :
    (p : ℝ) ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, |A| * (1 + log |(discr F : ℝ)|) = B := ⟨_, rfl⟩
  have hD : 0 ≤ log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hB0 : 0 ≤ B := by rw [← hB]; positivity
  have hAB : A * (1 + log |(discr F : ℝ)|) ≤ B := by
    rw [← hB]; exact mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  rw [mul_assoc 100 |A|, hB]
  have hK0 : 0 ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have hBoundNonneg : 0 ≤ (c : ℝ) * (2 * (d + 100 * B)) ^ γ := by positivity
  have hSApplied := hS F W p hΔ hp hT hDegLt20 hNotSL
  clear hT hS
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have hEightLe : (8 : ℝ) ≤ p := by exact_mod_cast (by omega : 8 ≤ p)
  have hL : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    calc exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := by gcongr
      _ ≤ 8 := by norm_num
      _ ≤ p := hEightLe
  have hLogPow4 : 16 ≤ log p ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hL 4]
  have hLogPowLe : 2 ^ 17 * log p ^ 4 ≤ log p ^ 21 := by
    rw [show log p ^ 21 = log p ^ 17 * log p ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 17) (by positivity)
  have hh : ht (jInv2 W) ≤ log p ^ 21 + 100 * B := by
    rcases hSApplied with h | h
    · linarith
    · by_cases hx : jInv2 W / 1728 = 0 ∨ jInv2 W / 1728 = 1
      · have := height_le_nine_of_div_1728 (jInv2 W) hx
        linarith
      · push Not at hx
        have hHeightA := hA F hd (jInv2 W / 1728) hx.1 hx.2
        have hHeightJ := height_le_height_div_1728_add_nine (jInv2 W)
        linarith
  have hHtNonneg : 0 ≤ ht (jInv2 W) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hEstimate53 := hE F W p hΔ hNoCM5 hp hNotSL
  rw [hd] at hEstimate53
  have hsum : (d : ℝ) + ht (jInv2 W) ≤ 2 * max ((d : ℝ) + 100 * B) (log p ^ 21) := by
    linarith [le_max_left ((d : ℝ) + 100 * B) (log p ^ 21),
      le_max_right ((d : ℝ) + 100 * B) (log p ^ 21)]
  have hLogPowLe7 : (p : ℝ) ≤ c * (2 * max ((d : ℝ) + 100 * B) (log p ^ 21)) ^ γ :=
    hEstimate53.trans (by gcongr)
  rcases le_total (log p ^ 21) ((d : ℝ) + 100 * B) with hMN | hMN
  · rw [max_eq_left hMN] at hLogPowLe7
    linarith
  · rw [max_eq_right hMN, mul_pow, ← pow_mul, mul_comm 21 γ] at hLogPowLe7
    have h2 : (p : ℝ) ≤ c * 2 ^ γ * log p ^ (21 * γ) := by rw [mul_comm 21 γ]; linarith
    have := bound_of_log_power_inequality c γ p (by linarith) h2
    linarith

private theorem twenty_le_double_exp_threshold : 20 ≤ exceptionalPrimeThreshold := by
  have h : TorsionImageBounds.doubleExp 3 ≤ exceptionalPrimeThreshold := by
    rw [TorsionImageBounds.threshold_eq_doubleExp_2170]
    exact TorsionImageBounds.double_exp_mono (by norm_num)
  have h3 : TorsionImageBounds.doubleExp 3 = 256 := by norm_num [TorsionImageBounds.doubleExp]
  rw [h3] at h
  exact le_trans (by norm_num) h

private theorem log_le_nat_log_two_add_one (n : ℕ) (hn : 1 ≤ n) : log n ≤ Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnPos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : log n < (Nat.log 2 n + 1 : ℕ) * log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log hnPos (by exact_mod_cast hlt)
  have hLogTwoLt := Real.log_two_lt_d9
  have hLogTwoPos : 0 < log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  have : ((Nat.log 2 n : ℝ) + 1) * log 2 ≤ (Nat.log 2 n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 n + 1 := by positivity
    nlinarith
  linarith

private theorem degree_term_le_prime_bound_term (c γ d A D : ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) :
    720 * d ≤ c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ := by
  set x := 2 * (d + 100 * A * (2 + Nat.log 2 D))
  have hx : 2 * d ≤ x := by omega
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · have : d = 0 := by omega
    simp [this]
  have hxLePow : x ≤ x ^ γ := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ γ := Nat.pow_le_pow_right hpos hγ
  calc 720 * d = 360 * (2 * d) := by ring
    _ ≤ c * x ^ γ := Nat.mul_le_mul hc (hx.trans hxLePow)

private theorem exceptional_prime_le_explicit_bound (hS : SmallJHeightOrRadicalOfSmallImage) (c γ : ℕ)
    (A : ℕ → ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) (hE : ExceptionalPrimePolynomialBound c γ)
    (hA : ∀ d, FieldInequalityAt d (1 / 100) (A d)) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (hNoCM5 : NoComplexMultiplication W) (hp : p.Prime)
    (hNotSL : ¬ GaloisImageContainsSL W p) :
    p ≤ fullImageThreshold c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
  set d := finrank ℚ F with hd
  set D := (discr F).natAbs with hDDef
  have hlast := degree_term_le_prime_bound_term c γ d (A d) D hc hγ
  have hThreshLe : hugePrimeThreshold ≤ exceptionalPrimeThreshold := TorsionImageBounds.huge_prime_threshold_le_threshold
  unfold fullImageThreshold
  generalize exceptionalPrimeThreshold = T at hThreshLe ⊢
  by_cases hLarge19 : hugePrimeThreshold ≤ p ∧ 720 * d < p
  swap
  · rw [not_and_or] at hLarge19
    rcases hLarge19 with h | h
    · omega
    · push Not at h
      omega
  obtain ⟨hT, hDegLt20⟩ := hLarge19
  have hMain := large_exceptional_prime_real_bound hS c γ d (A d) hE (hA d) F hd.symm W p hΔ hNoCM5 hp hT hDegLt20 hNotSL
  clear hT hThreshLe
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by simpa [hDDef] using discr_ne_zero F)
  have hDiscAbs : |(discr F : ℝ)| = (D : ℝ) := by
    rw [hDDef, Nat.cast_natAbs, Int.cast_abs]
  have hLogLe81 := log_le_nat_log_two_add_one D hD1
  rw [hDiscAbs, abs_of_nonneg (Nat.cast_nonneg _)] at hMain
  have hmono : (c : ℝ) * (2 * (d + 100 * (A d : ℝ) * (1 + log D))) ^ γ ≤
      c * (2 * (d + 100 * (A d : ℝ) * (2 + Nat.log 2 D))) ^ γ := by
    have h1 : 0 ≤ 1 + log (D : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hD1))
    gcongr _ * (2 * (_ + _ * ?_)) ^ _
    linarith
  have hcast : (p : ℝ) ≤ ((T + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * A d * (2 + Nat.log 2 D))) ^ γ : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ T + 120 * d + 1 := by positivity
    linarith
  exact_mod_cast hcast

public theorem galois_image_bounds_of_height_bounds : FullImageThresholdsOfJHeightOrRadical := by
  intro hS hBound c γ A hc hγ hE hA
  have hThreshMono : NumberFieldFullImageBound (fun d D => fullImageThreshold c γ d (A d) D) := by
    intro F _ _ W p hΔ hNoCM5 hp hlt hdisc
    have hp20 : 20 ≤ p := by
      have : 20 ≤ fullImageThreshold c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
        have h3 := twenty_le_double_exp_threshold
        unfold fullImageThreshold
        generalize exceptionalPrimeThreshold = T at h3 ⊢
        omega
      exact le_of_lt (lt_of_le_of_lt this hlt)
    refine hBound F W p hΔ hp hp20 hdisc ?_
    by_contra hNotSL
    have := exceptional_prime_le_explicit_bound hS c γ A hc hγ hE hA F W p hΔ hNoCM5 hp hNotSL
    exact absurd hlt (not_lt.mpr this)
  refine ⟨hThreshMono, ?_⟩
  intro W p hΔ hNoCM5 hp hlt
  have hd : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hD : (discr ℚ).natAbs = 1 := by rw [discr_rat]; rfl
  refine hThreshMono ℚ W p hΔ hNoCM5 hp (by simpa [hd, hD] using hlt) ?_
  rw [discr_rat]
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hp.one_lt.ne' (by exact_mod_cast this)

end ArithmeticResults
