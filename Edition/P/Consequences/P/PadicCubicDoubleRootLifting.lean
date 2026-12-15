/- Reading edition
Shows that a monic cubic whose discriminant vanishes has a common root with its derivative
over fields of characteristic not 2 or 3, then lifts this to p-adic divisibility.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

private theorem cubic_double_root_of_disc_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (a b c : F)
    (h : a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 = 0) :
    ∃ x : F, 3 * x ^ 2 + 2 * a * x + b = 0 ∧ x ^ 3 + a * x ^ 2 + b * x + c = 0 := by
  by_cases hD : 3 * b - a ^ 2 = 0
  · have hq : 27 * c - 9 * a * b + 2 * a ^ 3 = 0 := by
      refine pow_eq_zero_iff (n := 2) two_ne_zero |>.mp ?_
      linear_combination (-27) * h - 4 * (3 * b - a ^ 2) ^ 2 * hD
    refine ⟨-a / 3, ?_, ?_⟩
    · field_simp
      linear_combination hD
    · field_simp
      linear_combination hq
  · have hBoundD : 2 * (3 * b - a ^ 2) ≠ 0 := mul_ne_zero h2 hD
    obtain ⟨x, hx⟩ : ∃ x, x * (2 * (3 * b - a ^ 2)) = a * b - 9 * c :=
      ⟨_, div_mul_cancel₀ _ hBoundD⟩
    refine ⟨x, ?_, ?_⟩
    · refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hBoundD)
      linear_combination (3 * (x * (2 * (3 * b - a ^ 2)) + (a * b - 9 * c)) +
        4 * a * (3 * b - a ^ 2)) * hx - 9 * h
    · refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hBoundD)
      linear_combination ((x * (2 * (3 * b - a ^ 2))) ^ 2 +
        x * (2 * (3 * b - a ^ 2)) * (a * b - 9 * c) + (a * b - 9 * c) ^ 2 +
        2 * a * (3 * b - a ^ 2) * (x * (2 * (3 * b - a ^ 2)) + (a * b - 9 * c)) +
        4 * b * (3 * b - a ^ 2) ^ 2) * hx + (2 * a ^ 3 - 9 * a * b + 27 * c) * h

private theorem cubic_double_root_zmod (p : ℕ) [Fact p.Prime] (a b c : ZMod p)
    (h : a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 = 0) :
    ∃ x : ZMod p, 3 * x ^ 2 + 2 * a * x + b = 0 ∧ x ^ 3 + a * x ^ 2 + b * x + c = 0 := by
  have hp : p.Prime := Fact.out
  by_cases h2 : p = 2
  · subst h2
    decide +revert
  by_cases h3 : p = 3
  · subst h3
    decide +revert
  refine cubic_double_root_of_disc_zero ?_ ?_ a b c h
  · rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  · rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)

theorem padic_cubic_double_root_of_disc_dvd : CubicRepeatedRootModP := by
  intro p _ a b c h
  have key (y : ℤ_[p]) : (p : ℤ_[p]) ∣ y ↔ PadicInt.toZMod y = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  simp only [key, map_add, map_sub, map_mul, map_pow, map_ofNat] at h ⊢
  obtain ⟨x, hx⟩ := cubic_double_root_zmod p _ _ _ h
  refine ⟨(x.val : ℤ_[p]), ?_⟩
  simpa only [map_natCast, ZMod.natCast_zmod_val] using hx

end ArithmeticResults.ConductorCount2
