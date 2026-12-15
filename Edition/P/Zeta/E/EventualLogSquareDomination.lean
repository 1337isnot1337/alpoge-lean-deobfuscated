/- Reading edition
Proves an elementary polynomial inequality for x at least 2, and shows that for large x a
combination of logarithmic and step-count terms is dominated by the squared logarithm of
x.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.CorrelationBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem succ_mul_le_pow_six {x : ℝ} (hx : 2 ≤ x) : (x + 1) * x ≤ x ^ 6 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have hSixthPowSplit : x ^ 6 = x ^ 4 * x ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

theorem eventually_scale_sum_le_log_sq (β₀ A a : ℝ) (K₀ Q cH windowProfileFamily2 bound5 upperExponent c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      3 * Real.log Support2.sc.lo + Real.log Q + Support2.sc.n * R.agreeOn * (((Support2.K + 2 : ℕ) : ℝ) + 4) ≤
        Real.log Support2.x ^ 2 := by
  refine ⟨max 2 (Real.exp (3 * |B| + Real.log K₀ + 1)), ?_⟩
  intro Support2 R hx
  have hx2 : (2 : ℝ) ≤ Support2.x := (le_max_left _ _).trans hx
  have hx0 : 0 < Support2.x := by linarith
  have hl : 3 * |B| + Real.log K₀ + 1 ≤ Real.log Support2.x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (le_max_right _ _).trans hx
  have hK₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_natCast_nonneg K₀
  have hB : 0 ≤ |B| := abs_nonneg B
  have hOneLeLogX : 1 ≤ Real.log Support2.x := by linarith
  have hs := Support2.hSieve2
  have hT : (100 : ℝ) ≤ Support2.sc.T := Support2.sc.hundred_le_T
  have hh : 1 ≤ Support2.h := by
    have : (1 : ℝ) ≤ Support2.sc.T ^ c := one_le_pow₀ (by linarith)
    linarith [hs.hPowLeH]
  have hOneLeLo : 1 ≤ Support2.sc.lo := by
    have : (1 : ℝ) ≤ (Support2.h * Support2.sc.T) ^ c := one_le_pow₀ (by nlinarith)
    linarith [hs.lamLower]
  have hlo : Real.log Support2.sc.lo ≤ |B| * Real.log Support2.x :=
    calc Real.log Support2.sc.lo ≤ Real.log Support2.sc.Y := Real.log_le_log (by linarith) Support2.sc.lo_le_Y
      _ ≤ B * Real.log Support2.x := hs.hLogBound18
      _ ≤ |B| * Real.log Support2.x := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hQ : Real.log (Q : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hFiveLeQ
    exact Real.log_le_log (by linarith) (by exact_mod_cast R.hQK0)
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hAgreeOnNonneg : 0 ≤ R.agreeOn := div_nonneg hη.le (Nat.cast_nonneg _)
  have hAgreeOnUpper : R.agreeOn ≤ Support2.η * (Support2.x ^ 6)⁻¹ := by
    have h := R.hEtaDivUpper
    rw [Real.rpow_neg hx0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hn : (Support2.sc.n : ℝ) ≤ Support2.x + 1 := by
    rw [hs.n_eq]
    exact (Nat.ceil_lt_add_one hx0.le).le
  have hKEtaEqLogX : (Support2.K : ℝ) * Support2.η = Real.log Support2.x := Support2.primeField
  have hEtaLeOneFiftieth : Support2.η ≤ 1 / 50 := Support2.etaLe
  have hXSixthPos : 0 < Support2.x ^ 6 := by positivity
  have hLogXAddOneLeX : Real.log Support2.x + 1 ≤ Support2.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h3 : (Support2.sc.n : ℝ) * R.agreeOn * (((Support2.K + 2 : ℕ) : ℝ) + 4) ≤ 1 := by
    push_cast
    have hKAddNonneg : 0 ≤ (Support2.K : ℝ) + 2 + 4 := by positivity
    have hNAgreeOnBound : (Support2.sc.n : ℝ) * R.agreeOn ≤ (Support2.x + 1) * (Support2.η * (Support2.x ^ 6)⁻¹) :=
      mul_le_mul hn hAgreeOnUpper hAgreeOnNonneg (by linarith)
    calc (Support2.sc.n : ℝ) * R.agreeOn * ((Support2.K : ℝ) + 2 + 4)
        ≤ (Support2.x + 1) * (Support2.η * (Support2.x ^ 6)⁻¹) * ((Support2.K : ℝ) + 2 + 4) :=
          mul_le_mul_of_nonneg_right hNAgreeOnBound hKAddNonneg
      _ = (Support2.x + 1) * ((Support2.K : ℝ) * Support2.η + 6 * Support2.η) * (Support2.x ^ 6)⁻¹ := by ring
      _ ≤ (Support2.x + 1) * Support2.x * (Support2.x ^ 6)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hXSixthPos.le)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [hKEtaEqLogX]
          linarith
      _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one hXSixthPos).2 (succ_mul_le_pow_six hx2)
  have h4 : 3 * |B| * Real.log Support2.x + Real.log K₀ + 1 ≤ Real.log Support2.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Real.log Support2.x),
      mul_nonneg (sub_nonneg.2 hOneLeLogX) (by linarith : (0 : ℝ) ≤ Real.log K₀ + 1)]
  nlinarith

end ZetaTheory.CorrelationBound
