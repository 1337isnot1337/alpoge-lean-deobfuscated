/- Reading edition
Shows that local avoidance of every prime square forces a constant polynomial’s value to
be squarefree, yielding infinitely many suitable prime inputs.
-/

module
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace ConstantInfiniteSquarefreePrimes

theorem eval_eq_coeff_zero_of_natDegree_zero {f : ℤ[X]} (hf : f.natDegree = 0) (a : ℤ) : f.eval a = f.coeff 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eval_C, coeff_C_zero]

theorem squarefree_of_no_prime_sq_dvd {c : ℤ} (h : ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ^ 2 ∣ c)) : Squarefree c := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro l hl hdvd
  apply h l hl
  have : ((l * l : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hdvd
  simpa [sq] using this

end ConstantInfiniteSquarefreePrimes

open ConstantInfiniteSquarefreePrimes in
theorem constant_infinite_squarefree_primes : ConstantInfiniteSquarefreePrimes := by
  intro f _ hfCond hloc
  have hc : Squarefree (f.coeff 0) := by
    refine squarefree_of_no_prime_sq_dvd fun l hl => ?_
    obtain ⟨a, -, ha⟩ := hloc l hl
    rwa [eval_eq_coeff_zero_of_natDegree_zero hfCond] at ha
  have hSquarefreePrimes : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, eval_eq_coeff_zero_of_natDegree_zero hfCond, hc, and_true]
  rw [hSquarefreePrimes]
  exact Nat.infinite_setOfPred_prime

end ArithmeticCore.PolynomialValues2
