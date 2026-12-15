/- Reading edition
Uses the factorial lower bound on T and nonnegativity of heights and field constants to
deduce k ≤ g, s + r ≤ g, and 0 ≤ J.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

private theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_nonneg20 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height2 c := by
  unfold height2
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)]

private theorem fieldConstant_nonneg3 (K : Type) [Field K] [NumberField K] : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem fieldHeightConstant_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ fieldConstant2 K := by
  unfold fieldConstant2
  linarith [Real.log_natCast_nonneg (finrank ℚ K), fieldConstant_nonneg3 K]

private theorem le_succ_pow_self (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem le_derivative_threshold (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem local_derivative_bounds : ParameterBoundStatement := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK hApproximation hKW hT hNatDeg2 hIndexJ
  refine ⟨(le_derivative_threshold k K s y).trans (hT.trans (hApproximation.trans hNatDeg2)),
    hK.trans ((le_succ_pow_self K).trans (hKW.trans hNatDeg2)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (height_nonneg20 c) (fieldHeightConstant_nonneg F))).trans hIndexJ

end ArithmeticCore.FixedDegree2
