/- Reading edition
Proves that for sufficiently large x, the shifted refined grid point satisfies two-sided
bounds on its base scale β and upper bounds by Z on both its step count K and exp(K η).
-/

module

public import P.Zeta.G.GridParameterDefinitions

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem refinedGridPoint_bounds (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (η η' h Z : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h)
    (hη : 0 < η') (hη₁ : η' ≤ 1 / 50), x ^ (-a) ≤ η → η * x ^ (-7 : ℝ) ≤ η' → (K₁ : ℝ) * η' = Real.log x → x ≤ q₀ →
    (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ (refinedGridPoint x η' h q₀ K₁ hh hη hη₁).β ∧
      (refinedGridPoint x η' h q₀ K₁ hh hη hη₁).β ≤ h * x / (q₀ : ℝ) ^ 2 ∧
      ((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ) ≤ Z ∧
      Real.exp ((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K * (refinedGridPoint x η' h q₀ K₁ hh hη hη₁).η) ≤ Z := by
  refine ⟨3, ?_⟩
  intro x hx η η' h Z q₀ K₁ hh hη hη₁ hZPos hEtaIso hK₁ hxq hQ0Bound
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq3 : (3 : ℝ) ≤ q₀ := le_trans hx hxq
  have hQ0Pos : (0 : ℝ) < q₀ := by linarith
  have hQ0SqPos : (0 : ℝ) < (q₀ : ℝ) ^ 2 := by positivity
  have hxLeSqPrime : x ≤ (q₀ : ℝ) ^ 2 := by nlinarith
  set A := Real.log ((q₀ : ℝ) ^ 2 / x) with hAEq5
  have hA : 0 ≤ A := Real.log_nonneg ((one_le_div hx0).mpr hxLeSqPrime)
  have hExpNegA : Real.exp (-A) = x / (q₀ : ℝ) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos hQ0SqPos hx0), inv_div]
  have hLogSq : Real.log ((q₀ : ℝ) ^ 2) = A + Real.log x := by
    rw [hAEq5, Real.log_div hQ0SqPos.ne' hx0.ne']; ring
  set stepCount := shiftStepCount x η' q₀ with hKDef3
  have hKLower4 : A / η' ≤ (stepCount : ℝ) := Nat.le_ceil _
  have hKUpper4 : (stepCount : ℝ) < A / η' + 1 := Nat.ceil_lt_add_one (div_nonneg hA hη.le)
  have hlo : A ≤ (stepCount : ℝ) * η' := (div_le_iff₀ hη).mp hKLower4
  have hhi : (stepCount : ℝ) * η' < A + η' := by
    have := mul_lt_mul_of_pos_right hKUpper4 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hEtaLeOne : η' ≤ 1 := by linarith
  have hβ : (refinedGridPoint x η' h q₀ K₁ hh hη hη₁).β = h * Real.exp (-((stepCount : ℝ) * η')) := rfl
  have hK : ((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ) = (stepCount : ℝ) + K₁ := by
    show ((stepCount + K₁ : ℕ) : ℝ) = _
    push_cast; ring
  have hEtaEq : (refinedGridPoint x η' h q₀ K₁ hh hη hη₁).η = η' := rfl
  have hS : ((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η' ≤ Real.log ((q₀ : ℝ) ^ 2) + 1 := by
    rw [hK, add_mul, hK₁, hLogSq]; linarith
  have hLogSqAddOneLeSq : Real.log ((q₀ : ℝ) ^ 2) + 1 ≤ (q₀ : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos hQ0SqPos; linarith
  have hOneLePowMulEta : 1 ≤ x ^ (a + 7) * η' := by
    have hPowProductEqOne : x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      have : a + 7 + (-a + -7) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η * x ^ (-7 : ℝ) :=
      mul_le_mul_of_nonneg_right hZPos (Real.rpow_nonneg hx0.le _)
    have h2 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η' := le_trans h1 hEtaIso
    calc (1 : ℝ) = x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) := hPowProductEqOne.symm
      _ ≤ x ^ (a + 7) * η' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
  have hPowLeLargerPow : x ^ (a + 7) ≤ x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxpos : 0 ≤ x ^ (a + 7) := Real.rpow_nonneg hx0.le _
  have hOneLeLargerPow : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hQSqMulThreeLePowTen : (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 10 := by
    have hThreeLeQPowEight : (3 : ℝ) ≤ (q₀ : ℝ) ^ 8 := by
      calc (3 : ℝ) ≤ q₀ := hq3
        _ = (q₀ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q₀ : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hThreeLeQPowEight hQ0SqPos.le
      _ = (q₀ : ℝ) ^ 10 := by ring
  have hQPowTenLeZ : (q₀ : ℝ) ^ 10 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity) hOneLeLargerPow) hQ0Bound
  have hExpOneLeThree : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    rw [hβ]
    have hle : -(A + 1) ≤ -((stepCount : ℝ) * η') := by linarith
    have : Real.exp (-(A + 1)) = x / (q₀ : ℝ) ^ 2 / Real.exp 1 := by
      rw [neg_add, Real.exp_add, hExpNegA, Real.exp_neg, div_eq_mul_inv]
      ring
    calc h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) = h * Real.exp (-(A + 1)) := by
          rw [this]; field_simp
      _ ≤ h * Real.exp (-((stepCount : ℝ) * η')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
  ·
    rw [hβ]
    have hle : -((stepCount : ℝ) * η') ≤ -A := by linarith
    calc h * Real.exp (-((stepCount : ℝ) * η')) ≤ h * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
      _ = h * x / (q₀ : ℝ) ^ 2 := by rw [hExpNegA]; ring
  ·
    have hK0 : (0 : ℝ) ≤ ((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ) := Nat.cast_nonneg _
    calc ((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ)
        ≤ ((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ) * (x ^ (a + 7) * η') :=
          le_mul_of_one_le_right hK0 hOneLePowMulEta
      _ = (((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η') * x ^ (a + 7) := by ring
      _ ≤ (q₀ : ℝ) ^ 2 * x ^ (a + 7) :=
          mul_le_mul_of_nonneg_right (le_trans hS hLogSqAddOneLeSq) hxpos
      _ ≤ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) := by
          apply mul_le_mul (by nlinarith) hPowLeLargerPow hxpos (by positivity)
      _ ≤ Z := hQ0Bound
  ·
    rw [hEtaEq]
    calc Real.exp (((refinedGridPoint x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η')
        ≤ Real.exp (Real.log ((q₀ : ℝ) ^ 2) + 1) := Real.exp_le_exp.mpr hS
      _ = (q₀ : ℝ) ^ 2 * Real.exp 1 := by rw [Real.exp_add, Real.exp_log hQ0SqPos]
      _ ≤ (q₀ : ℝ) ^ 2 * 3 := mul_le_mul_of_nonneg_left hExpOneLeThree hQ0SqPos.le
      _ ≤ (q₀ : ℝ) ^ 10 := hQSqMulThreeLePowTen
      _ ≤ Z := hQPowTenLeZ

end ZetaTheory.PrimeScaleAux
