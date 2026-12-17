/- Reading edition
Proves the root approximation bound from assumed uniform linear form, power vector
height, evaluation expansion, Mahler coefficient, near root evaluation, embedding
height, root separation and form height inputs. The case where the polynomial vanishes
at the embedded point uses root separation. The other case uses the linear form bound.
Warning: `formHeight2` is the absolute log projective height.
-/

module
public import P.Roth.P.PolynomialApproximationEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem polynomial_bound_of_mahler_estimates {A : ℕ → ℕ → ℕ → ℕ} (hL : UniformCountingBounds A) (hP : PowerVectorHeightBound) (hS : PolynomialEvaluationExpansion)
    (hM : MahlerCoefficientBounds) (hR : EvaluationBoundNearRoot) (hH : EmbeddingHeightBound) (hSep : MahlerRootSeparationBound) (hB : FormHeightAndSupNormLowerBounds) :
    RootApproximationBounds (rootApproximationConstant A) := by
  intro k d t F _ _ hd σ α P hP0 hPCondition β hβ hPairingNeZero
  obtain ⟨hM1, hCoeffBound⟩ := hM k P hP0 hPCondition
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with hMDef
  have hMPos : 0 < M := by linarith
  obtain ⟨hα0, hAlphaHeightBound⟩ := hB.1 F 1 ![α]
  set hh := formHeightWithDiscriminant ![α] with hDef2
  have hOneLeHeight : 1 ≤ hh := by linarith
  have hKCastNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hDCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hANonneg : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (rootApproximationConstant A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [rootApproximationConstant]; push_cast; ring
  rw [hcast]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hNegPowMLe : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := hSep k P hP0 hPCondition (σ α) β hPa hβ (Ne.symm hPairingNeZero)
    refine le_trans ?_ hsep
    apply mul_le_mul _ hNegPowMLe (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P hPCondition
  have hPowerCoeffSumNeZero : ∑ j, σ (powerVector k α j) * (coefficientVector k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have hLinearFormBound := hL (k + 1) d t F hd σ (powerVector k α) (coefficientVector k P) hPowerCoeffSumNeZero
  rw [← hsum] at hLinearFormBound
  have hRootBound := hR k P hPCondition (σ α) β hβ
  have hCoeffVectorNeZero : coefficientVector k P ≠ 0 := by
    intro h; apply hPowerCoeffSumNeZero; simp [h]
  have hs1 : 1 ≤ intSupNorm (coefficientVector k P) := hB.2 _ _ hCoeffVectorNeZero
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (powerVector k α)
  have hPowerVectorBound := hP F k α
  have hPowerVectorHeightLe : formHeightWithDiscriminant (powerVector k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : formHeightWithDiscriminant (powerVector k α) = hh + (formHeight2 (powerVector k α) - formHeight2 ![α]) := by
      simp only [hDef2, formHeightWithDiscriminant]; ring
    rw [e1]
    have : (k : ℝ) * formHeight2 ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) hKCastNonneg
    nlinarith
  have hEmbeddingHeightBound := hH F σ α
  rw [hd] at hEmbeddingHeightBound
  set embeddingNormMax := max 1 ‖σ α‖ with hHs
  have hOneLeMax3 : 1 ≤ embeddingNormMax := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have hExponentEq : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have hExponentNonneg : 0 ≤ E := by rw [hExponentEq]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ intSupNorm (coefficientVector k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hCoeffBound (by linarith)
  have hTwoPowPos : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow hTwoPowPos.le hMPos.le, Real.rpow_def_of_pos hTwoPowPos, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * embeddingNormMax ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * embeddingNormMax ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * intSupNorm (coefficientVector k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := hLinearFormBound
      _ ≤ ‖σ α - β‖ * 2 ^ k * embeddingNormMax ^ k * M := hRootBound
      _ = ‖σ α - β‖ * (2 ^ k * embeddingNormMax ^ k * M) := by ring
  have hNegPowMulMEq : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [hExponentEq]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hMPos]; ring_nf
  have hNormMaxPowLeExp : embeddingNormMax ^ k ≤ Real.exp ((k : ℝ) * (d * formHeight2 ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) hEmbeddingHeightBound k
  have hTwoPowEqExp : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log hTwoPowPos, Real.log_pow]
  have hExpProductBound : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * embeddingNormMax ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * formHeight2 ![α]))) := by
          rw [hTwoPowEqExp]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * formHeight2 ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left hPowerVectorHeightLe hANonneg
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [hExponentEq]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left hLogTwoLeOne hKCastNonneg
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * formHeight2 ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * formHeight2 ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) hDCastNonneg
            have := mul_le_mul_of_nonneg_left hc hKCastNonneg
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right hKCastNonneg hLogTwoLeOne
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) hOneLeHeight
          have hQuadraticExponentLe : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, hQuadraticExponentLe]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * embeddingNormMax ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * embeddingNormMax ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * embeddingNormMax ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [hNegPowMulMEq]; exact mul_le_mul_of_nonneg_right hExpProductBound (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * embeddingNormMax ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end ArithmeticCore.Roth2.Subspace2
