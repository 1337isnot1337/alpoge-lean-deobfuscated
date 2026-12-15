/- Reading edition
P.M24302 · Solving the Fibonacci inequality for the radical

Write F = Fₙ and R = rad F. The hypothesis is F² ≤ 4K (30 F R)^(1 + ε), for each ε > 0
with some K. At n = 1 it reads 1 ≤ 4K · 30^(1 + ε), so K is positive (source lines 10–15).

Put A = 4K · 30^(1 + ε). Dividing by F^(1 + ε) leaves F^(1 − ε) ≤ A R^(1 + ε)
(lines 34–47), so R is at least a constant times F^((1 − ε)/(1 + ε)). This exponent is
below 1 and tends to 1 as ε tends to 0.

For a given δ the proof takes ε = δ/2. Then (1 − δ)(1 + ε) ≤ 1 − ε (line 39), and F ≥ 1
allows the smaller exponent. The result is R ≥ A^(−1/(1 + ε)) F^(1 − δ).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private lemma fibonacci_radical_constant_pos {ε K : ℝ} (h : FibonacciRadicalInequalityAt ε K) : 0 < K := by
  have h1 := h 1 le_rfl
  by_contra hK
  have : 0 ≤ (30 * (Nat.fib 1 : ℝ) * abcRadical (Nat.fib 1)) ^ (1 + ε) := by positivity
  simp only [Nat.fib_one, Nat.cast_one, one_pow] at h1 this
  nlinarith

theorem fibonacci_radical_lower_of_inequality : FibonacciRadicalLowerOfInequality := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB (δ / 2) (by positivity)
  set ε := δ / 2 with hε
  have hKSpec := fibonacci_radical_constant_pos hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have hAPos : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos hAPos _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (abcRadical (Nat.fib n) : ℝ)
  have hFPos : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have hFOne : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have hRNonneg : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) hRNonneg hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul hAPos.le, ← Real.rpow_mul hFPos.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) hRNonneg, Real.mul_rpow (by norm_num) hFPos.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have hExpIneq : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ hAPos]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add hFPos]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos hFPos _
        nlinarith

end ArithmeticResults
