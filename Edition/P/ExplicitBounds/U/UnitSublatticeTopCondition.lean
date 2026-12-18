/- Reading edition
Proves `unitSublattice_top_spec`. From `K.ScaleInequalities`,
`DepthWeightBounds K dep τ`, and `PrimeStepConditions R q m`, it derives
`hasUpperDefectBound K q (R.scaledBasePoint q m) R.endpointFrame`.
Two private lemmas bound powers of `K.Q` using `Nat.log 2 K.Q`. The proof
applies a symmetrization level estimate to a transferred point and then
bounds the resulting distance and volume terms.
-/

import P.ExplicitBounds.P.PrimeChainTransferBounds
import P.ExplicitBounds.F.FrameActionRealization

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace PrimeStepConditions
variable {R : ChainFrame K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem pow_nineteen_le_two_pow_log (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem two_pow_log_sq_mul_two_le_pow {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem unitSublattice_top_spec (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ) (hg : PrimeStepConditions R q m) :
    hasUpperDefectBound K q (R.scaledBasePoint q m) R.endpointFrame := by
  intro y e hy he hNearIndep
  set Λ := R.scaledBasePoint q m
  obtain ⟨g, hoff, hdist⟩ := hg.has_transfer_move h hs
  obtain ⟨-, -, -, -, hSymmBound, -, -, hShift6, -⟩ := Symmetrization.symmetrization_laws_hold coupling_laws_hold
      height_prime_laws_hold TowerApproximation2.general_approximation_statements
  have hsym : Symmetrization.NearIndepFixed K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using hShift6 K.level R.I R.endpointFrame g⁻¹ y e _ _ 1 hNearIndep
      (inv_action_of_transfer_close h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : norm2 (g • y).centerByFirstMoment = norm2 y.centerByFirstMoment := ScaleParameters.centered_norm_rename g hy.1
  have hY : 0 ≤ norm2 y.centerByFirstMoment := normOf_nonneg _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.Q_lower_bound
  have hk₁ := pow_nineteen_le_two_pow_log K.Q
  have hk₂ := two_pow_log_sq_mul_two_le_pow hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have hQPowLeTwoPow : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have hTwoPowMulTwoLeQPow : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have hTwiceK : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have hSqrtTwoPowEq : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have hScaledRhoLeLevel : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.quarterRootScale :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.quarterRootScale := h.low.1
  have hD := h.degree_budget_pos
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_rho
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.one_le_q_pow_real 10) hρ
  have hc : 2 * K.level.degreeEstimateConstant * (K.level.quarterRootScale : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.degreeEstimate_bound
      _ ≤ K.J := div_le_self h.j_pos.le (h.one_le_q_pow_real 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have hScaledSumBound : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.degreeEstimateConstant * (K.level.quarterRootScale : ℝ) ^ 2) ≤ K.level.cutoffAt :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.cutoffAt := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.degreeErrorBudget <
      K.level.candidatePrimes.card := by
    apply h.lt_prime_card_of_le_budget
    have e₁ := h.hundred_mul_q_pow_le_real (i := 1) (j := 10) (by norm_num)
    have e₂ := h.hundred_mul_q_pow_le_real (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.degreeErrorBudget ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.budgetBounds.1, h.budgetBounds.2.1]
    rw [pow_one] at e₁
    nlinarith [h.one_le_q_pow_real 10, h.one_le_mu, h.q_pos]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J := by
    have := h.lambda_pos; have := h.j_pos; positivity
  have ha' : 0 ≤ K.levelLambdaDivPow 60 * K.J := mul_nonneg (h.scaled_lambda_pos 60).le h.j_pos.le
  have main := hSymmBound K.level R.I _ _ _ _ (hg.almostSuperadditive_neg_adjustedFiltrationDegree h hs) ha ha'
    (div_nonneg h.j_pos.le (h.q_pow_pos 60).le) h.budgetBounds.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 hScaledRhoLeLevel hScaledSumBound hsym he hcard
  rw [hSqrtTwoPowEq, hnorm] at main
  have hvol : (A.pl q).relativeVolume Λ = 0 := ((A.pl q).centeredLift_bounds ((m : ℝ≥0) • R.y₀) 0).2.1
  have hSmulVolumeZero : (A.pl q).relativeVolume (g • Λ) = 0 := (A.height_smul_origin_fixed q g _).1.trans hvol
  have hinv : LocalDegreeBounds.adjustedFiltrationDegree d q (g • Λ) (g • y) = LocalDegreeBounds.adjustedFiltrationDegree d q Λ y :=
    (LocalDegreeBounds.renaming_invariance A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((LocalDegreeBounds.local_lipschitz_bounds A d q _ _ hSmulVolumeZero hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have hLogMulDistBound : Real.log (q : ℕ) * (norm2 y.centerByFirstMoment * dist (g • Λ) Λ) ≤
      2 * K.levelLambdaDivPow 11 * K.J * norm2 y.centerByFirstMoment :=
    calc _ ≤ Real.log (q : ℕ) * (norm2 y.centerByFirstMoment * (m * (2 * (K.Q : ℝ) ^ 2 * K.lambdaScale))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lambdaScale) * norm2 y.centerByFirstMoment := by ring
      _ ≤ K.chainSpacing * (2 * (K.Q : ℝ) ^ 2 * K.lambdaScale) * norm2 y.centerByFirstMoment := by
          have := h.lambda_pos
          gcongr
          linarith [hg.hi, h.scaleWidthBound.1]
      _ = 2 * K.levelLambdaDivPow 11 * K.J * norm2 y.centerByFirstMoment := by
          have h₁ := K.chain_spacing_mul_scaled_lambda 0
          rw [zero_add, K.scaled_lambda_zero] at h₁
          rw [← h.q_pow_mul_scaled_lambda (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * norm2 y.centerByFirstMoment) * h₁
  have hJPos := h.j_pos
  have hE : ∀ {i j : ℕ}, i ≤ j → K.levelLambdaDivPow j * K.J ≤ K.levelLambdaDivPow i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.scaled_lambda_antitone hij) hJPos.le
  have hScaleDecay : ∀ {i j : ℕ}, i < j → 100 * (K.levelLambdaDivPow j * K.J) ≤ K.levelLambdaDivPow i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.hundred_mul_scaled_lambda_le hij) hJPos.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J / 2 ^ k ≤ K.levelLambdaDivPow 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.q_pow_pos 19) hQPowLeTwoPow
      _ = K.levelLambdaDivPow 11 * K.J := by
          have := h.q_pos.ne'
          rw [K.scaled_lambda_eq_div_pow]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J / 2 ^ k + 2 * (K.levelLambdaDivPow 60 * K.J) +
      2 * K.levelLambdaDivPow 11 * K.J) * norm2 y.centerByFirstMoment ≤ K.levelLambdaDivPow 10 * K.J * norm2 y.centerByFirstMoment := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), hScaleDecay (i := 10) (j := 11) (by norm_num),
      mul_pos (h.scaled_lambda_pos 11) hJPos]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J +
      2 * (K.levelLambdaDivPow 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.lambdaScale * K.J := by
    have hP : 0 < K.lambdaScale * K.J := mul_pos h.lambda_pos hJPos
    have b₁ : K.levelLambdaDivPow 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.scaled_lambda_zero] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.one_le_q_pow_real 8))).trans_eq (by ring)
    have b₂ := h.hundred_mul_q_pow_le_real (i := 9) (j := 10) (by norm_num)
    have b₃ := h.hundred_mul_q_pow_le_real (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lambdaScale * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lambdaScale * K.J) := by
          gcongr
          linarith [h.q_pow_pos 9]
      _ = (K.Q : ℝ) ^ 11 * K.lambdaScale * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J +
      2 * (K.levelLambdaDivPow 60 * K.J)) * K.level.stepApproximationError ≤ K.levelLambdaDivPow 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J +
          2 * (K.levelLambdaDivPow 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.lambdaScale * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.levelLambdaDivPow 49 * K.J := by
          have := h.q_pos.ne'
          rw [K.scaled_lambda_eq_div_pow]
          field_simp
  have c₃ : K.levelLambdaDivPow 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.levelLambdaDivPow 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.levelLambdaDivPow 60 * K.J := by
      rw [K.scaled_lambda_eq_div_pow, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left hJPos.le h.one_le_lambda
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      hScaleDecay (i := 40) (j := 41) (by norm_num), mul_pos (h.scaled_lambda_pos 41) hJPos]
  linarith [mul_le_mul_of_nonneg_right hB he]

end PrimeStepConditions

end ArithBounds.PrimeFrameApproximation
