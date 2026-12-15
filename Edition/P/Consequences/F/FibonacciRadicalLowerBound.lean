/- Reading edition
Derives a lower bound for Fibonacci radicals from the assumed Fibonacci radical
inequalities by choosing ε = δ/2 and establishing positivity of the constant.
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
  have hKPos := fibonacci_radical_constant_pos hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have hAPos : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos hAPos _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (abcRadical (Nat.fib n) : ℝ)
  have hFactorPos4 : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have hOneLeF : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have hRBound : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) hRBound hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul hAPos.le, ← Real.rpow_mul hFactorPos4.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) hRBound, Real.mul_rpow (by norm_num) hFactorPos4.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have hExp : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ hAPos]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add hFactorPos4]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos hFactorPos4 _
        nlinarith

end ArithmeticResults
