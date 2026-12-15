/- Reading edition
Verifies numerical inequalities on parameters x, η, n and depth, showing a squared error
term is at most n² and the total approximation error is at most x^(−A).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize.ErrorBudget

theorem error_bound_chain {A A₁ h₁ CP x η errorTerm5 : ℝ} {n eq eA h₀ : ℕ} (hAGe : 4 ≤ A) (hA₁ : A₁ = 30 * A + 40)
    (hh₁ : A₁ ≤ h₁) (hOneBound2 : 20 * A + 20 ≤ h₁) (hCPOne : 1 ≤ CP) (hXLarge3 : 10 ^ 4 ≤ x) (hEtaPos8 : 0 < η)
    (hη : η ≤ x ^ (-h₁)) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (hLogNonneg50 : 0 ≤ Real.log x)
    (hLogPowLe2 : Real.log x ^ 6 ≤ x) (hRateAux : 10 ^ 4 * (CP + 1) * Real.log x ^ 6 ≤ n)
    (heq : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3) (heLeA : eA ≤ eq)
    (hLogTwoGe : x ^ (2 * A + 2) < 2 ^ h₀) (hLogTwoLe6 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2))
    (hε0 : 0 ≤ errorTerm5) (hε : errorTerm5 ≤ (n : ℝ) ^ (-3 : ℝ) + x ^ (-(A₁ / 3))) :
    (errorTerm5 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) ≤ 1 / 2 ∧
    (2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀)) * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) + 3 * η ≤ x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hNGeOne : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hNPos : (0 : ℝ) < n := by linarith
  have hRpowNonneg : ∀ a : ℝ, 0 ≤ x ^ a := fun a => Real.rpow_nonneg hx0.le a
  have xle : ∀ a b : ℝ, a ≤ b → x ^ a ≤ x ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hRpowAdd : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have hXInvLe : x ^ (-1 : ℝ) ≤ 1 / 10 ^ 4 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hXLarge3
  have key : ∀ c : ℝ, c ≤ -A - 1 → x ^ c ≤ x ^ (-A) / 10 ^ 4 := by
    intro c hc
    calc x ^ c ≤ x ^ (-A + -1) := xle _ _ (by linarith)
      _ = x ^ (-A) * x ^ (-1 : ℝ) := (hRpowAdd _ _).symm
      _ ≤ x ^ (-A) * (1 / 10 ^ 4) := mul_le_mul_of_nonneg_left hXInvLe (hRpowNonneg _)
      _ = x ^ (-A) / 10 ^ 4 := by ring
  have hXNegALe : x ^ (-A) ≤ 1 := (xle _ _ (by linarith)).trans_eq (Real.rpow_zero x)
  have hXNegANonneg : 0 ≤ x ^ (-A) := hRpowNonneg _
  have hLogXGe : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have hOneLeLog : 1 ≤ Real.log x ^ 6 := one_le_pow₀ hLogXGe
  have hLogLeNPrime : 10 ^ 4 * Real.log x ^ 6 ≤ n := by
    nlinarith only [hRateAux, mul_nonneg (by linarith : (0 : ℝ) ≤ CP) (by positivity : (0 : ℝ) ≤ Real.log x ^ 6)]
  have hCPLe : CP ≤ x / 10 ^ 4 := by
    nlinarith only [hRateAux, hnx, mul_le_mul_of_nonneg_left hOneLeLog (by linarith : (0 : ℝ) ≤ CP + 1)]
  have heq2 : (eq : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    calc (eq : ℝ) ^ 2 = (eq : ℝ) * eq := sq _
      _ ≤ (2 * n * Real.log x ^ 3) * (2 * n * Real.log x ^ 3) :=
          mul_self_le_mul_self (Nat.cast_nonneg _) heq
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have hSqrtEtaLe : Real.sqrt η ≤ x ^ (-(A₁ / 2)) := by
    have hEtaSq : η ≤ x ^ (-(A₁ / 2)) * x ^ (-(A₁ / 2)) := by
      rw [hRpowAdd]; exact hη.trans (xle _ _ (by linarith))
    exact (Real.sqrt_le_sqrt hEtaSq).trans_eq (Real.sqrt_mul_self (hRpowNonneg _))
  have hSqrtEtaLe4 : Real.sqrt η ≤ x ^ (-(A₁ / 4)) := hSqrtEtaLe.trans (xle _ _ (by linarith))
  have hB : CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η) ≤
      (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
    calc CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)
        ≤ (x / 10 ^ 4) * x * (3 * x ^ (-(A₁ / 4))) :=
          mul_le_mul (mul_le_mul hCPLe hnx hNPos.le (div_nonneg hx0.le (by norm_num))) (by linarith)
            (add_nonneg (add_nonneg (hRpowNonneg _) (hRpowNonneg _)) (Real.sqrt_nonneg _))
            (mul_nonneg (div_nonneg hx0.le (by norm_num)) hx0.le)
      _ = 3 / 10 ^ 4 * (x ^ (2 : ℝ) * x ^ (-(A₁ / 4))) := by rw [Real.rpow_two]; ring
      _ = 3 / 10 ^ 4 * x ^ ((2 : ℝ) + -(A₁ / 4)) := by rw [hRpowAdd]
      _ ≤ 3 / 10 ^ 4 * (x ^ (-3 * A - 2) * x ^ (-3 * A - 2)) := by
          rw [hRpowAdd]; exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
      _ ≤ (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
          nlinarith only [mul_nonneg (hRpowNonneg (-3 * A - 2)) (hRpowNonneg (-3 * A - 2))]
  have hSqrtProdLe : Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-3 * A - 2) / 16 :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_mul_self (div_nonneg (hRpowNonneg _) (by norm_num)))
  have hScaledSqrtLe : (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η))
        ≤ (2 * x ^ (2 * A + 2)) * (x ^ (-3 * A - 2) / 16) :=
          mul_le_mul hLogTwoLe6 hSqrtProdLe (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hRpowNonneg _))
      _ = (x ^ (2 * A + 2) * x ^ (-3 * A - 2)) / 8 := by ring
      _ = x ^ (-A) / 8 := by rw [hRpowAdd, show 2 * A + 2 + (-3 * A - 2) = -A by ring]
  have hEtaScaledLe : (2 : ℝ) ^ h₀ * η ≤ x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * η ≤ (2 * x ^ (2 * A + 2)) * x ^ (-h₁) :=
          mul_le_mul hLogTwoLe6 hη hEtaPos8.le (mul_nonneg (by norm_num) (hRpowNonneg _))
      _ = 2 * x ^ (2 * A + 2 + -h₁) := by rw [mul_assoc, hRpowAdd]
      _ ≤ 2 * (x ^ (-A) / 10 ^ 4) := by
          exact mul_le_mul_of_nonneg_left (key _ (by linarith)) (by norm_num)
      _ ≤ x ^ (-A) / 8 := by linarith
  have hSqrtNDivLe : Real.sqrt (n / 2 ^ h₀) ≤ x ^ (-A) / 8 := by
    have hp : (0 : ℝ) < 2 ^ h₀ := by positivity
    have e : x ^ (-A) * x ^ (-A) * x ^ (2 * A + 2) = x ^ 2 := by
      rw [hRpowAdd, hRpowAdd, show -A + -A + (2 * A + 2) = (2 : ℝ) by ring, Real.rpow_two]
    have hEtaSq : (n : ℝ) / 2 ^ h₀ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) := by
      rw [div_le_iff₀ hp]
      calc (n : ℝ) ≤ x := hnx
        _ ≤ x ^ 2 / 64 := by nlinarith only [mul_le_mul_of_nonneg_left hXLarge3 hx0.le, hXLarge3]
        _ = (x ^ (-A) / 8) * (x ^ (-A) / 8) * x ^ (2 * A + 2) := by rw [← e]; ring
        _ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) * 2 ^ h₀ :=
            mul_le_mul_of_nonneg_left hLogTwoGe.le
              (mul_nonneg (div_nonneg hXNegANonneg (by norm_num)) (div_nonneg hXNegANonneg (by norm_num)))
    exact (Real.sqrt_le_sqrt hEtaSq).trans_eq (Real.sqrt_mul_self (div_nonneg hXNegANonneg (by norm_num)))
  have hQ : (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) ≤ 3 * x ^ (-A) / 8 := by
    rw [mul_add]; linarith only [hScaledSqrtLe, hEtaScaledLe, hSqrtNDivLe]
  have hTotalNonneg : 0 ≤ (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) hEtaPos8.le)) (Real.sqrt_nonneg _)
  have hyL : x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ 1 / 10 ^ 4 := by
    calc x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ x ^ (-(A₁ / 3)) * x * x :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnx (hRpowNonneg _)) hLogPowLe2 (by positivity)
            (mul_nonneg (hRpowNonneg _) hx0.le)
      _ = x ^ (-(A₁ / 3) + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
      _ ≤ x ^ (-A) / 10 ^ 4 := key _ (by linarith)
      _ ≤ 1 / 10 ^ 4 := by linarith
  have hn3 : (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3 = 1 := by
    rw [Real.rpow_neg hNPos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero 3 hNPos.ne')
  have hs : errorTerm5 + Real.sqrt η ≤ (n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3)) := by
    have : Real.sqrt η ≤ x ^ (-(A₁ / 3)) := hSqrtEtaLe.trans (xle _ _ (by linarith))
    linarith
  have hMainLe : (errorTerm5 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hs0 : 0 ≤ errorTerm5 + Real.sqrt η := add_nonneg hε0 (Real.sqrt_nonneg _)
    have hK : 0 ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by positivity
    calc (errorTerm5 + Real.sqrt η) * n * (eq : ℝ) ^ 2
        ≤ (errorTerm5 + Real.sqrt η) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left heq2 (mul_nonneg hs0 hNPos.le)
      _ = (errorTerm5 + Real.sqrt η) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) := by ring
      _ ≤ ((n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3))) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) :=
          mul_le_mul_of_nonneg_right hs hK
      _ = 4 * Real.log x ^ 6 * ((n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3) +
            8 * (x ^ (-(A₁ / 3)) * n * Real.log x ^ 6) * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := by
          rw [hn3]
          have hMul13 := mul_le_mul_of_nonneg_right hyL (sq_nonneg (n : ℝ))
          have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hNPos.le hNGeOne
          linarith only [hMul13, hnn, hLogLeNPrime]
  have hQBound : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 3 * x ^ (-A) / 8 →
      Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro Q hQNonneg2 hQ'
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hLog2Nonneg : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have heALogLeEq : (eA : ℝ) * Real.log 2 ≤ eq :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne).trans (by exact_mod_cast heLeA)
    have hSqLe5 : ((eA : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
      calc ((eA : ℝ) * Real.log 2) ^ 2 = ((eA : ℝ) * Real.log 2) * ((eA : ℝ) * Real.log 2) := sq _
        _ ≤ (eq : ℝ) * eq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) hLog2Nonneg) heALogLeEq
        _ = (eq : ℝ) ^ 2 := (sq _).symm
        _ ≤ _ := heq2
    have e2 : x ^ (-A) * x * x = x ^ (-A + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    have hQnLog : Q * n * Real.log x ^ 6 ≤ 3 / 8 * (1 / 10 ^ 4) := by
      calc Q * n * Real.log x ^ 6 ≤ (3 * x ^ (-A) / 8) * x * x :=
            mul_le_mul (mul_le_mul hQ' hnx hNPos.le (by linarith)) hLogPowLe2 (by positivity)
              (mul_nonneg (by linarith) hx0.le)
        _ = 3 / 8 * (x ^ (-A) * x * x) := by ring
        _ = 3 / 8 * x ^ (-A + 2) := by rw [e2]
        _ ≤ 3 / 8 * x ^ (-1 : ℝ) := by
            exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
        _ ≤ 3 / 8 * (1 / 10 ^ 4) := by
            exact mul_le_mul_of_nonneg_left hXInvLe (by norm_num)
    calc Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ Q * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left hSqLe5 (mul_nonneg hQNonneg2 hNPos.le)
      _ ≤ (n : ℝ) ^ 2 := by
          have hMul13 := mul_le_mul_of_nonneg_right hQnLog (sq_nonneg (n : ℝ))
          linarith only [hMul13, sq_nonneg (n : ℝ)]
  have hThreeEta : 3 * η ≤ 3 * (x ^ (-A) / 10 ^ 4) := by
    have := key (-h₁) (by linarith); linarith
  exact ⟨hMainLe, by linarith only [hQ, hXNegALe], hQBound _ hTotalNonneg hQ, by linarith only [hQ, hThreeEta, hXNegANonneg]⟩

end ZetaTheory.SieveParams.IndexSize.ErrorBudget
