import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic.GCongr

/-! # When does the cubic detect a prime? -/

namespace CubicRadical

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- One strict bound suffices, even if either of the other factors is zero. -/
theorem shortFactor {x y z M : Γ} (hx : x < M) (hy : y ≤ M) (hz : z ≤ M) :
    x * y * z < M ^ 3 := by
  have hM : 0 < M := lt_of_le_of_lt zero_le hx
  calc
    x * y * z ≤ x * M * M := by gcongr
    _ < M * M * M := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hx hM) hM
    _ = M ^ 3 := by rw [pow_three, mul_assoc]

-- Project 01 · P.M31345 · lines 35–47 · adapted
/-- With x, y, z the values of a, b, a − b, the ultrametric inequality supplies hz. -/
theorem product_lt_cube_iff {x y z : Γ} (hz : z ≤ max x y) :
    x * y * z < max x y ^ 3 ↔ x ≠ y ∨ z ≠ y := by
  constructor
  · intro h
    by_contra! same
    rw [same.1, same.2, max_self, pow_three, mul_assoc] at h
    exact lt_irrefl _ h
  · intro h
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact shortFactor (lt_max_of_lt_right hxy) (le_max_right _ _) hz
    · rw [max_self] at hz ⊢
      have hzy := hz.lt_of_ne (by simpa using h)
      rw [mul_comm]
      rw [← mul_assoc]
      exact shortFactor hzy le_rfl le_rfl
    · rw [mul_comm x y]
      exact shortFactor (lt_max_of_lt_left hyx) (le_max_left _ _) hz

/-- Division by the middle value turns equality with y into equality with one. -/
theorem quotient_iff {x y z : Γ} (hz : z ≤ max x y) (hy : y ≠ 0) :
    x * y * z < max x y ^ 3 ↔ x / y ≠ 1 ∨ z / y ≠ 1 := by
  simp only [product_lt_cube_iff hz, ne_eq, div_eq_one_iff_eq hy]

open NumberField IsDedekindDomain

-- Project 01 · P.M31345 · lines 11–20, 35–47 · adapted
/-- The cubic and the quotient detect exactly the same primes. -/
theorem detects_iff {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) :
    v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3 ↔
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1 := by
  have diff : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    rw [sub_div, div_self (by exact_mod_cast hb)]
  rw [map_mul, map_mul, diff, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
  exact quotient_iff (v.intValuation.map_sub a b) (v.intValuation_ne_zero b hb)

-- Project 01 · P.M31345 · lines 22–25, 48–62 · adapted
/-- On the arithmetic domain these primes form a finite set of divisors. -/
theorem finitePrimes {F : Type} [Field F] [NumberField F] (a b : 𝓞 F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1}.Finite := by
  have nonzero : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have finite : {v : HeightOneSpectrum (𝓞 F) | v.intValuation (a * b * (a - b)) < 1}.Finite := by
    simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
    exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  apply finite.subset
  intro v hv
  exact ((detects_iff v a b hb).mpr hv).trans_le
    (pow_le_one₀ zero_le (max_le (v.intValuation_le_one a) (v.intValuation_le_one b)))

end CubicRadical
