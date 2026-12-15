/- Reading edition
Writes the binomial upper tail as a sum of Bernstein polynomials, shows its derivative is
monotone on [0, 1/2] so it is convex there, and deduces the scaling bound for multipliers
in [0, 1].
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open Polynomial

private def upperTailPoly (m : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1), bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)

private theorem binomialUpperTail_eq_eval (m : ℕ) (s : ℝ) :
    binomialUpperTail (m + 1) s = (upperTailPoly m).eval s := by
  rw [binomialUpperTail, upperTailPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m + 1 := Finset.mem_range.mp hi
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show m + 1 - 1 - i = 2 * m + 1 - (m + 1 + i) by omega]
  simp [bernsteinPolynomial]

private theorem derivative_upperTailPoly (m : ℕ) :
    derivative (upperTailPoly m) = ((2 * m + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ (2 * m) m := by
  have h : ∀ i, derivative (bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)) =
      ((2 * m + 1 : ℕ) : ℝ[X]) * (bernsteinPolynomial ℝ (2 * m) (m + i) -
        bernsteinPolynomial ℝ (2 * m) (m + (i + 1))) := by
    intro i
    rw [show m + 1 + i = m + i + 1 by omega, bernsteinPolynomial.derivative_succ,
      show 2 * m + 1 - 1 = 2 * m by omega, Nat.add_assoc m i 1]
  have hs := Finset.sum_range_sub' (fun i => bernsteinPolynomial ℝ (2 * m) (m + i)) (m + 1)
  rw [upperTailPoly, derivative_sum, Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hs,
    bernsteinPolynomial.eq_zero_of_lt ℝ (show 2 * m < m + (m + 1) by omega), add_zero,
    sub_zero]

private theorem derivative_upperTailPoly_monotoneOn (m : ℕ) :
    MonotoneOn (fun x => (derivative (upperTailPoly m)).eval x) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have e : ∀ z : ℝ, (derivative (upperTailPoly m)).eval z =
      ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) * (z * (1 - z)) ^ m := by
    intro z
    rw [derivative_upperTailPoly, bernsteinPolynomial, show 2 * m - m = m by omega]
    simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one, mul_pow]
    ring
  simp only [e]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ m) (by positivity)
  · nlinarith [hx.1, hx.2]
  · nlinarith [hx.1, hx.2, hy.1, hy.2]

private theorem binomialUpperTail_convexOn (m : ℕ) : ConvexOn ℝ (Set.Icc 0 (1 / 2)) (binomialUpperTail (m + 1)) := by
  have hf : binomialUpperTail (m + 1) = fun s => (upperTailPoly m).eval s := funext (binomialUpperTail_eq_eval m)
  have hd :
      deriv (fun s => (upperTailPoly m).eval s) = fun x => (derivative (upperTailPoly m)).eval x :=
    funext fun x => Polynomial.deriv _
  rw [hf]
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (Polynomial.continuous _).continuousOn
    (Polynomial.differentiable _).differentiableOn ?_
  rw [interior_Icc, hd]
  exact (derivative_upperTailPoly_monotoneOn m).mono Set.Ioo_subset_Icc_self

private theorem binomialUpperTail_zero (m : ℕ) : binomialUpperTail (m + 1) 0 = 0 := by
  simp [binomialUpperTail]

theorem binomial_upper_tail_scaling : BinomialUpperTailScaling := by
  intro n c s hn hc0 hc1 hs0 hs1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (binomialUpperTail_convexOn m).2 (show s ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨hs0, hs1⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) by norm_num) hc0 (sub_nonneg.2 hc1) (by ring)
  simpa [binomialUpperTail_zero] using h

end ArithmeticCore.Roth2

end
