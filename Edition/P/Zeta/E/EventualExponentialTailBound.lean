/- Reading edition
Shows that for sufficiently large x an expression involving the logarithm of q0 times an
exponentially decaying factor is bounded by one over three times the square root of x.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.CorrelationBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}

theorem eventually_exp_tail_le_inv_sqrt (β₀ A a : ℝ) (K₀ Q cH windowProfileFamily2 bound5 upperExponent c : ℕ) (B C : ℝ) : ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (Support2.sc.n : ℝ) ^ 2 * (((Support2.K + 2 : ℕ) : ℝ) + 1) *
          Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log Support2.x) / 10) ≤
        1 / (3 * Real.sqrt Support2.x) := by
  have key : ∀ (F E x P e n K l : ℝ), 0 ≤ F → 0 ≤ E → 1 ≤ x → 48 * F * (1 + E) ≤ x → 1 ≤ P → 0 ≤ e →
      P * e * x ^ 9 ≤ 1 → 0 ≤ n → n ≤ 2 * x → 0 ≤ K → K ≤ 4 * x * P → 0 ≤ l → l ≤ (1 + E) * x →
      F * n ^ 2 * K * l * e ≤ 1 / (3 * Real.sqrt x) := by
    intro F E x P e n K l hF hE hx hxF hP he0 he hNLower hn hK0 hK hLogQNonneg4 hl
    have hx0 : 0 ≤ x := by linarith
    have hPe : 0 ≤ P * e := mul_nonneg (by linarith) he0
    have hn2 : n ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hNLower hn 2
    have h1 : F * n ^ 2 * K * l * e ≤ F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      apply mul_le_mul _ hl hLogQNonneg4 (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hn2 hF) hK hK0 (by positivity)
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hThreeSqrtXPos : 0 < 3 * Real.sqrt x := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ hThreeSqrtXPos]
    calc F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e * (3 * Real.sqrt x)
        = (48 * F * (1 + E)) * Real.sqrt x * x ^ 4 * (P * e) := by ring
      _ ≤ x * x * x ^ 4 * (P * e) := by
        apply mul_le_mul_of_nonneg_right _ hPe
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hxF hsq hs0 hx0
      _ = x ^ 6 * (P * e) := by ring
      _ ≤ x ^ 9 * (P * e) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) hPe
      _ = P * e * x ^ 9 := by ring
      _ ≤ 1 := he
  refine ⟨max 2 (48 * (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2) *
    (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)))), ?_⟩
  intro Support2 R hx
  have hx2 : 2 ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hMaxRightLeX := le_trans (le_max_right _ _) hx
  have hx0 : 0 < Support2.x := by linarith
  have hx1 : 1 ≤ Support2.x := by linarith
  have ha := R.ha0_2
  have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  have htx : Real.log Support2.x ≤ Support2.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hE : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) :=
    add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  have hXPowPos : 0 < Support2.x ^ a := Real.rpow_pos_of_pos hx0 a
  have hP1 : 1 ≤ Support2.x ^ a := Real.one_le_rpow hx1 ha
  have hη := Support2.hEtaLower4
  rw [Real.rpow_neg hx0.le] at hη
  have hKMulInvPowLeLog : (Support2.K : ℝ) * (Support2.x ^ a)⁻¹ ≤ Real.log Support2.x := by
    rw [← Support2.primeField]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
  have hKLeLogMulPow : (Support2.K : ℝ) ≤ Real.log Support2.x * Support2.x ^ a := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hXPowPos] at hKMulInvPowLeLog
  have hK : (((Support2.K + 2 : ℕ) : ℝ) + 1) ≤ 4 * Support2.x * Support2.x ^ a := by
    push_cast
    have h1 : Real.log Support2.x * Support2.x ^ a ≤ Support2.x * Support2.x ^ a := mul_le_mul_of_nonneg_right htx hXPowPos.le
    have h2 : Support2.x ^ a ≤ Support2.x * Support2.x ^ a := le_mul_of_one_le_left hXPowPos.le hx1
    linarith
  have hn : (Support2.sc.n : ℝ) ≤ 2 * Support2.x := by
    rw [Support2.hSieve2.n_eq]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
  have hLogQNonneg4 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by exact_mod_cast R.hqZeroPrime.one_lt.le)
  have hLogQLower : ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log Support2.x ≤ Real.log R.q₀ := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) R.hqZeroLower
  have hLogQUpper : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log Support2.x := by
    rw [← Real.log_rpow hx0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
    exact Real.log_le_log hQZeroPos R.hLogQBound5
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log R.q₀ ≤ (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8))) * Support2.x := by
    nlinarith [mul_le_mul_of_nonneg_left htx hE]
  have he : Support2.x ^ a * Real.exp (-(Real.log R.q₀ - Real.log Support2.x) / 10) * Support2.x ^ 9 ≤ 1 := by
    have hXNinthPowEqExp : Support2.x ^ 9 = Real.exp (9 * Real.log Support2.x) := by
      rw [show (9 : ℝ) * Real.log Support2.x = ((9 : ℕ) : ℝ) * Real.log Support2.x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    rw [hXNinthPowEqExp, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (by linarith : (0 : ℝ) ≤ (cH : ℝ) - 1)) hLogXNonneg,
      mul_nonneg ha hLogXNonneg]
  exact key _ _ _ _ _ _ _ _ (by positivity) hE hx1 hMaxRightLeX hP1 (Real.exp_pos _).le he (Nat.cast_nonneg _) hn
    (by positivity) hK hLogQNonneg4 hl

end ZetaTheory.CorrelationBound
