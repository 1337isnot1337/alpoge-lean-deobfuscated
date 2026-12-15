/- Reading edition
P.M94984 · When is 1 + x + ⋯ + xⁿ⁻¹ a perfect power?

Let x, y, q ≥ 2 and n ≥ 3 be integers with 1 + x + ⋯ + xⁿ⁻¹ = y^q. Assume the abc inequality for
coprime positive integers at ε = 1/17 with constant K. The result is xⁿ ≤ (4K)¹⁷.

Multiplying the equation by x − 1 gives (x − 1) y^q + 1 = xⁿ, and abc applies to this triple
(source lines 30–35). Powers do not change a radical, so its radical R is at most
(x − 1) · y · x ≤ x² y (lines 36–48). The 17th power of abc has integer exponents:
  (xⁿ)¹⁷ ≤ K¹⁷ R¹⁸ ≤ K¹⁷ (x² y)¹⁸
(lines 55–59). To remove y, use x y^q ≤ 2(x − 1) y^q ≤ 2xⁿ, where x ≥ 2 is needed (lines 60–66).
Raise the previous inequality to the power q and multiply it by x¹⁸. The right side becomes
  K^(17q) x^(36q) (x y^q)¹⁸ ≤ 2¹⁸ K^(17q) x^(36q + 18n)
(lines 73–78).

The left side is x^(17nq + 18). Lines 18–24 show
  17nq + 18 ≥ nq + 36q + 18n for n ≥ 3 and q ≥ 2, except for n = 3, q = 2.
So a factor x^(nq) is left over, and (xⁿ)^q ≤ 2¹⁸ K^(17q) ≤ ((4K)¹⁷)^q. The q-th root is the
result (lines 79–85). For n = q = 3 both sides of the exponent inequality are 171.

The excluded case has no solutions: x² < 1 + x + x² < (x + 1)² lies between two consecutive
squares (lines 10–16). Solutions do exist for other exponents, for example 1 + 18 + 18² = 7³
and 1 + 7 + 7² + 7³ = 20².
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem three_term_geometric_sum_ne_square {x : ℕ} (hx : 0 < x) (y : ℕ) :
    ∑ i ∈ Finset.range 3, x ^ i ≠ y ^ 2 := by
  intro h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hxy : x < y := by nlinarith
  have hyx : y < x + 1 := by nlinarith
  omega

private theorem geometric_sum_exponent_bound {n q : ℕ} (hn : 3 ≤ n) (hq : 2 ≤ q) (h : ¬(n = 3 ∧ q = 2)) :
    n * q + (36 * q + 18 * n) ≤ 17 * n * q + 18 := by
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hnLarge2
  · have hq3 : 3 ≤ q := by omega
    nlinarith
  · nlinarith [Nat.mul_le_mul (Nat.sub_le_sub_right hnLarge2 4) (Nat.sub_le_sub_right hq 2),
      Nat.sub_add_cancel hnLarge2, Nat.sub_add_cancel hq]

theorem geometric_sum_bound_of_natural_abc : GeometricSumBoundOfNaturalAbc := by
  rintro ⟨hmul, hRadicalPow, hle, -⟩ K hK x y n q hx hy hn hq hS
  have hIneq : n * q + (36 * q + 18 * n) ≤ 17 * n * q + 18 :=
    geometric_sum_exponent_bound hn hq fun h ↦ three_term_geometric_sum_ne_square (by omega) y (h.1 ▸ h.2 ▸ hS)
  have hsum : (x - 1) * y ^ q + 1 = x ^ n := by
    rw [← hS]
    zify [(by omega : 1 ≤ x)]
    linear_combination geom_sum_mul (x : ℤ) n
  have habc := hK ((x - 1) * y ^ q) 1 (x ^ n) (Nat.mul_pos (by omega) (by positivity)) one_pos
    (Nat.coprime_one_right _) hsum
  have hRadLe : abcRadical ((x - 1) * y ^ q * 1 * x ^ n) ≤ x * y * x := by
    rw [mul_one]
    calc abcRadical ((x - 1) * y ^ q * x ^ n) ≤ abcRadical ((x - 1) * y ^ q) * abcRadical (x ^ n) := hmul _ _
      _ ≤ abcRadical (x - 1) * abcRadical (y ^ q) * abcRadical (x ^ n) := Nat.mul_le_mul_right _ (hmul _ _)
      _ = abcRadical (x - 1) * abcRadical y * abcRadical x := by rw [hRadicalPow y q (by omega), hRadicalPow x n (by omega)]
      _ ≤ x * y * x := Nat.mul_le_mul (Nat.mul_le_mul ((hle _ (by omega)).trans (by omega))
          (hle y (by omega))) (hle x (by omega))
  set R : ℝ := (abcRadical ((x - 1) * y ^ q * 1 * x ^ n) : ℝ)
  have hRNonneg : 0 ≤ R := Nat.cast_nonneg _
  have hRLe : R ≤ (x : ℝ) ^ 2 * y := by
    have : R ≤ ((x * y * x : ℕ) : ℝ) := Nat.cast_le.mpr hRadLe
    push_cast at this
    linarith
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hxn : (0 : ℝ) < (x : ℝ) ^ n := by positivity
  push_cast at habc
  have hK0 : 0 < K := by
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (Real.rpow_nonneg hRNonneg (1 + 1 / 17))]
  have hPow17 : ((x : ℝ) ^ n) ^ 17 ≤ K ^ 17 * R ^ 18 := by
    calc ((x : ℝ) ^ n) ^ 17 ≤ (K * R ^ ((1 : ℝ) + 1 / 17)) ^ 17 := pow_le_pow_left₀ hxn.le habc 17
      _ = K ^ 17 * R ^ 18 := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hRNonneg]
        norm_num
  have hXYLe : (x : ℝ) * (y : ℝ) ^ q ≤ 2 * (x : ℝ) ^ n := by
    have hEqPow : ((x : ℝ) - 1) * (y : ℝ) ^ q + 1 = (x : ℝ) ^ n := by
      have := congrArg (fun m : ℕ ↦ (m : ℝ)) hsum
      push_cast [Nat.cast_sub (by omega : 1 ≤ x)] at this
      exact this
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ q)]
  have hPowQ : ((x : ℝ) ^ n) ^ q ≤ 2 ^ 18 * (K ^ 17) ^ q := by
    have hX : (0 : ℝ) < (x : ℝ) ^ (36 * q + 18 * n) := by positivity
    refine le_of_mul_le_mul_right ?_ hX
    calc ((x : ℝ) ^ n) ^ q * (x : ℝ) ^ (36 * q + 18 * n)
        = (x : ℝ) ^ (n * q + (36 * q + 18 * n)) := by rw [← pow_mul, ← pow_add]
      _ ≤ (x : ℝ) ^ (17 * n * q + 18) := pow_le_pow_right₀ hx1 hIneq
      _ = (((x : ℝ) ^ n) ^ 17) ^ q * (x : ℝ) ^ 18 := by ring
      _ ≤ (K ^ 17 * R ^ 18) ^ q * (x : ℝ) ^ 18 := by gcongr
      _ ≤ (K ^ 17 * ((x : ℝ) ^ 2 * y) ^ 18) ^ q * (x : ℝ) ^ 18 := by gcongr
      _ = (K ^ 17) ^ q * (x : ℝ) ^ (36 * q) * ((x : ℝ) * (y : ℝ) ^ q) ^ 18 := by ring
      _ ≤ (K ^ 17) ^ q * (x : ℝ) ^ (36 * q) * (2 * (x : ℝ) ^ n) ^ 18 := by gcongr
      _ = 2 ^ 18 * (K ^ 17) ^ q * (x : ℝ) ^ (36 * q + 18 * n) := by ring
  have h4 : (2 : ℝ) ^ 18 ≤ (4 ^ 17) ^ q :=
    calc (2 : ℝ) ^ 18 ≤ 4 ^ 17 := by norm_num
      _ ≤ (4 ^ 17) ^ q := le_self_pow₀ (by norm_num) (by omega)
  refine (pow_le_pow_iff_left₀ hxn.le (by positivity) (by omega : q ≠ 0)).mp ?_
  calc ((x : ℝ) ^ n) ^ q ≤ 2 ^ 18 * (K ^ 17) ^ q := hPowQ
    _ ≤ (4 ^ 17) ^ q * (K ^ 17) ^ q := by gcongr
    _ = ((4 * K) ^ 17) ^ q := by ring

end ArithmeticResults
