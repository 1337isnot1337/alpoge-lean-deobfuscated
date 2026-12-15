/- Reading edition
Shows that if |a| ≤ n < Wλ and W is positive, some integer e with |e| ≤ W satisfies 0 ≤ a
− eλ < λ.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

namespace ArithmeticCore.UniformSelection.Approximation3

theorem exists_bounded_rounding : BoundedRounding := by
  intro a lam n W hW ha hn
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have han := abs_le.1 ha
  have hLamBound : 0 < lam := by
    by_contra hl
    push_neg at hl
    nlinarith [abs_nonneg a]
  have h1 := Int.floor_le (a / lam)
  have h2 := Int.lt_floor_add_one (a / lam)
  have hInd2 : a / lam < W := (div_lt_iff₀ hLamBound).2 (by linarith [han.2])
  have hlo : -(W : ℝ) < a / lam := (lt_div_iff₀ hLamBound).2 (by linarith [han.1])
  refine ⟨⌊a / lam⌋, ?_, ?_, ?_⟩
  · have e1 : (⌊a / lam⌋ : ℝ) < W := lt_of_le_of_lt h1 hInd2
    have e2 : -(W : ℝ) - 1 < ⌊a / lam⌋ := by linarith
    have e1_2 : ⌊a / lam⌋ < (W : ℤ) := by exact_mod_cast e1
    have hGramEq2 : -(W : ℤ) - 1 < ⌊a / lam⌋ := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · have := (le_div_iff₀ hLamBound).1 h1
    linarith
  · have := (div_lt_iff₀ hLamBound).1 h2
    linarith

end ArithmeticCore.UniformSelection.Approximation3
