/- Reading edition
Uses Gaussian and Eisenstein norm representations of a prime and powers of norm-one
elements to show that two admissible parameters coincide or are reciprocals.
-/

module

public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria

@[expose] public section

namespace ArithmeticResults

private lemma gaussian_norm_sq_extract_prime {p x y : ℤ} (hp : Prime p)
    (hN : x ^ 2 + y ^ 2 = p ^ 2) (hy : p ∣ y) : ∃ k l : ℤ, x = p * k ∧ y = p * l ∧ k ^ 2 + l ^ 2 = 1 := by
  have hx2 : p ∣ x ^ 2 := by
    have : x ^ 2 = p ^ 2 - y ^ 2 := by linear_combination hN
    rw [this]
    exact dvd_sub (dvd_pow_self p two_ne_zero) (dvd_pow hy two_ne_zero)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hx2
  obtain ⟨l, hl⟩ := hy
  refine ⟨k, l, hk, hl, ?_⟩
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  apply mul_left_cancel₀ hp0
  rw [hk, hl] at hN
  linear_combination hN

private lemma eisenstein_norm_sq_extract_prime {p x y : ℤ} (hp : Prime p)
    (hN : x ^ 2 - x * y + y ^ 2 = p ^ 2) (hy : p ∣ y) :
    ∃ k l : ℤ, x = p * k ∧ y = p * l ∧ k ^ 2 - k * l + l ^ 2 = 1 := by
  have hx2 : p ∣ x ^ 2 := by
    have : x ^ 2 = p ^ 2 + x * y - y ^ 2 := by linear_combination hN
    rw [this]
    exact dvd_sub (dvd_add (dvd_pow_self p two_ne_zero) (dvd_mul_of_dvd_right hy x))
      (dvd_pow hy two_ne_zero)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hx2
  obtain ⟨l, hl⟩ := hy
  refine ⟨k, l, hk, hl, ?_⟩
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  apply mul_left_cancel₀ hp0
  rw [hk, hl] at hN
  linear_combination hN

private lemma gaussian_norm_one_pow_four {K : Type} [Field K] {θ : K} (hθ : θ ^ 2 + 1 = 0)
    {k l : ℤ} (h : k ^ 2 + l ^ 2 = 1) : ((k : K) + l * θ) ^ 4 = 1 := by
  have hNegOneLeK : -1 ≤ k := by nlinarith [sq_nonneg l]
  have hKLeOne : k ≤ 1 := by nlinarith [sq_nonneg l]
  have hNegOneLeL : -1 ≤ l := by nlinarith [sq_nonneg k]
  have hLLeOne : l ≤ 1 := by nlinarith [sq_nonneg k]
  interval_cases k <;> interval_cases l <;>
    first
    | (norm_num at h; done)
    | (push_cast; linear_combination)
    | (push_cast; linear_combination (θ ^ 2 - 1) * hθ)

private lemma eisenstein_norm_one_pow_six {K : Type} [Field K] {θ : K} (hθ : θ ^ 2 + θ + 1 = 0)
    {k l : ℤ} (h : k ^ 2 - k * l + l ^ 2 = 1) : ((k : K) + l * θ) ^ 6 = 1 := by
  have hNegOneLeK : -1 ≤ k := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have hKLeOne : k ≤ 1 := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have hNegOneLeL : -1 ≤ l := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have hLLeOne : l ≤ 1 := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  interval_cases k <;> interval_cases l <;>
    first
    | (norm_num at h; done)
    | (push_cast; linear_combination)
    | (push_cast; linear_combination (θ ^ 4 - θ ^ 3 + θ - 1) * hθ)
    | (push_cast; linear_combination (θ ^ 4 + 5 * θ ^ 3 + 9 * θ ^ 2 + 6 * θ) * hθ)

private lemma eq_or_inverse_of_power_products {K : Type} [Field K] {z zBar w u u' P Q : K} {n : ℕ}
    (hz : z * zBar = P) (hP : P ≠ 0) (hu : u * Q = z ^ n) (hu' : u' * Q = w ^ n)
    (hQ : Q ^ 2 = P ^ n) (h : zBar ^ n * w ^ n = P ^ n ∨ z ^ n * w ^ n = P ^ n) :
    u' = u ∨ u' * u = 1 := by
  have hPPowNe : P ^ n ≠ 0 := pow_ne_zero n hP
  have hQNeZero : Q ≠ 0 := by
    rintro rfl
    exact hPPowNe (by rw [← hQ]; ring)
  rcases h with h | h
  · left
    have hzb : zBar ≠ 0 := by
      rintro rfl
      exact hP (by rw [← hz]; ring)
    apply mul_right_cancel₀ (mul_ne_zero hQNeZero (pow_ne_zero n hzb))
    calc u' * (Q * zBar ^ n) = zBar ^ n * w ^ n := by rw [← hu']; ring
      _ = (z * zBar) ^ n := by rw [h, hz]
      _ = u * (Q * zBar ^ n) := by rw [mul_pow, ← hu];    ring
  · right
    apply mul_right_cancel₀ (pow_ne_zero 2 hQNeZero)
    calc u' * u * Q ^ 2 = z ^ n * w ^ n := by rw [← hu, ← hu']; ring
      _ = 1 * Q ^ 2 := by rw [h, hQ, one_mul]

private lemma gaussian_prime_fourth_power_products {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {θ : K}
    (hθ : θ ^ 2 + 1 = 0) {a b c d : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = p) :
    ((a : K) - b * θ) ^ 4 * ((c : K) + d * θ) ^ 4 = (p : K) ^ 4 ∨
      ((a : K) + b * θ) ^ 4 * ((c : K) + d * θ) ^ 4 = (p : K) ^ 4 := by
  have hPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hDetProduct2 : (a * d - b * c) * (a * d + b * c) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * hab - b ^ 2 * hcd
  rcases hPrimeInt.dvd_or_dvd (hDetProduct2 ▸ dvd_mul_right (p : ℤ) _) with h | h
  · left
    have hN : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, hKLNorm⟩ := gaussian_norm_sq_extract_prime hPrimeInt hN h
    have e : ((a : K) - b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c + b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d - b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination (-(b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, gaussian_norm_one_pow_four hθ hKLNorm, mul_one]
  · right
    have hN : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, hKLNorm⟩ := gaussian_norm_sq_extract_prime hPrimeInt hN h
    have e : ((a : K) + b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d + b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination ((b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, gaussian_norm_one_pow_four hθ hKLNorm, mul_one]

private lemma eisenstein_prime_sixth_power_products {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {θ : K}
    (hθ : θ ^ 2 + θ + 1 = 0) {a b c d : ℤ} (hab : a ^ 2 - a * b + b ^ 2 = p)
    (hcd : c ^ 2 - c * d + d ^ 2 = p) :
    ((a : K) - b - b * θ) ^ 6 * ((c : K) + d * θ) ^ 6 = (p : K) ^ 6 ∨
      ((a : K) + b * θ) ^ 6 * ((c : K) + d * θ) ^ 6 = (p : K) ^ 6 := by
  have hPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hDetProduct2 : (a * d - b * c) * (a * d + b * c - b * d) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * hab - b ^ 2 * hcd
  rcases hPrimeInt.dvd_or_dvd (hDetProduct2 ▸ dvd_mul_right (p : ℤ) _) with h | h
  · left
    have hN : (a * c - b * c + b * d) ^ 2 - (a * c - b * c + b * d) * (a * d - b * c) +
        (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 - c * d + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, hKLNorm⟩ := eisenstein_norm_sq_extract_prime hPrimeInt hN h
    have e : ((a : K) - b - b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * c + b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d - b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination (-(b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, eisenstein_norm_one_pow_six hθ hKLNorm, mul_one]
  · right
    have hN : (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
        (a * d + b * c - b * d) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 - c * d + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, hKLNorm⟩ := eisenstein_norm_sq_extract_prime hPrimeInt hN h
    have e : ((a : K) + b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d + b * c - b * d : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination ((b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, eisenstein_norm_one_pow_six hθ hKLNorm, mul_one]

theorem exceptional_parameter_eq_or_inverse : LiftSlopesEqualOrReciprocal := by
  intro K _ _ p j₀ u u' hp hu hu'
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases hu with ⟨a, b, θ, ⟨hj, hθ, hab, hu⟩ | ⟨hj, hθ, hab, hu⟩⟩ <;>
    rcases hu' with ⟨c, d, θ', ⟨hj', hCase, hcd, hu'⟩ | ⟨hj', hCase, hcd, hu'⟩⟩ <;>
    try (exfalso; omega)
  · obtain ⟨d₁, hSumSq, hw⟩ : ∃ d₁ : ℤ, c ^ 2 + d₁ ^ 2 = p ∧ (c : K) + d * θ' = c + d₁ * θ := by
      have : (θ' - θ) * (θ' + θ) = 0 := by linear_combination hCase - hθ
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨d, hcd, by rw [sub_eq_zero.mp h]⟩
      · refine ⟨-d, by linear_combination hcd, ?_⟩
        push_cast
        linear_combination d * h
    rw [hw] at hu'
    have hz : ((a : K) + b * θ) * ((a : K) - b * θ) = p := by
      have hab' : ((a : K)) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
      linear_combination hab' - (b : K) ^ 2 * hθ
    refine eq_or_inverse_of_power_products hz hp0 hu hu' (by ring) ?_
    exact gaussian_prime_fourth_power_products hp hθ hab hSumSq
  · obtain ⟨c₁, d₁, hSumSq, hw⟩ : ∃ c₁ d₁ : ℤ, c₁ ^ 2 - c₁ * d₁ + d₁ ^ 2 = p ∧
        (c : K) + d * θ' = c₁ + d₁ * θ := by
      have : (θ' - θ) * (θ' + θ + 1) = 0 := by linear_combination hCase - hθ
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨c, d, hcd, by rw [sub_eq_zero.mp h]⟩
      · refine ⟨c - d, -d, by linear_combination hcd, ?_⟩
        push_cast
        linear_combination d * h
    rw [hw] at hu'
    have hz : ((a : K) + b * θ) * ((a : K) - b - b * θ) = p := by
      have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
      linear_combination hab' - (b : K) ^ 2 * hθ
    refine eq_or_inverse_of_power_products hz hp0 hu hu' (by ring) ?_
    exact eisenstein_prime_sixth_power_products hp hθ hab hSumSq

end ArithmeticResults
