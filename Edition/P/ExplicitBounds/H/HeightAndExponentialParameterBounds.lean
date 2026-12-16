/- Reading edition
Proves exponential-tail, height, log-quadratic, and square-root bounds, then deduces
hasNegativeShearFamily for canonicalParameters under CanonicalScaleConditions using
CoordinateTranslation fiber transfer at (-s, 1) and local degree lifts.
-/

import P.ExplicitBounds.C.CanonicalScaleNumericalBounds
import P.ExplicitBounds.C.CoordinateTranslationTheorems
import P.ExplicitBounds.L.LocalDegreeEstimateAssembly
import P.ExplicitBounds.E.ExplicitBoundStatementBundles

open scoped NNReal
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

private theorem mul_exp_le_rpow_neg_half {J t k x : ℝ} (hOneLeJ : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (hExpNegLeInv : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeJ
  have hJInvNonneg : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeJ (by norm_num)
  calc k * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul hExpNegLeInv hExpNegLeInv e0 hJInvNonneg) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

private theorem height_neg_nat_le_rpow {J : ℝ} (hJGe9 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith

private theorem sq_mul_log_le_scale {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (hOneLeK4 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (hPowLeRoot : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (hExpNegLeInv : Real.exp (-t) ≤ J⁻¹) (hOneLeJ : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have hJPos : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have hJEqWPow : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJPos.le]
    norm_num
  have hOneLeT4 : 1 ≤ t := by linarith
  have hTSqLeW : t ^ 2 ≤ w := (pow_le_pow_right₀ hOneLeT4 (by norm_num)).trans hPowLeRoot
  have hw1 : 1 ≤ w := (one_le_pow₀ hOneLeT4).trans hTSqLeW
  have hLogJLeT : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp hJPos]
    rw [Real.exp_neg] at hExpNegLeInv
    exact (inv_le_inv₀ (Real.exp_pos t) hJPos).1 hExpNegLeInv
  rcases Nat.eq_zero_or_pos X with rfl | hPos3
  · simpa using hJPos.le
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK4
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hPos3
  have hTwoKXLeWPow : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have hWSqLeWPow : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have hLogTwoKXLeT : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (hJEqWPow ▸ hTwoKXLeWPow)).trans hLogJLeT
  have hLogTwoKXNonneg : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have hXSqLeWSq : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have hWCubeLeWPow : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht hXSqLeWSq (by positivity) (by linarith)) hLogTwoKXLeT hLogTwoKXNonneg (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right hTSqLeW (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := hJEqWPow ▸ hWCubeLeWPow

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n}

private theorem error_add_sqrt_dim_div_k_le (h : K.ScaleInequalities) (hLamLowerBound : (K.Q : ℝ) ^ 61 ≤ K.lambdaScale)
    (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.levelLambdaDivPow 60 + 1 + K.level.lam * √(n / K.k) ≤ 2 * K.levelLambdaDivPow 60 := by
  have hRatioGeOne : 1 ≤ K.levelLambdaDivPow 61 := (one_le_div (h.q_pow_pos 61)).2 hLamLowerBound
  have m := h.hundred_mul_scaled_lambda_le (i := 60) (j := 61) (by norm_num)
  have hQ := h.q_pow_pos 120
  have hInvQPowPos : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.q_pow_pos 60))
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) by ring, hk,
      div_le_div_iff₀ (h.q_pow_pos 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.n_le_q_real (mul_le_mul_of_nonneg_right h.hundred_le_q_real hQ.le)
            (mul_pos (by norm_num) hQ).le h.q_pos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq hInvQPowPos.le)
  have hl : K.level.lam * √((n : ℝ) / K.k) ≤ K.levelLambdaDivPow 60 / 10 := by
    calc K.level.lam * √((n : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.lambda_pos.le
      _ = K.levelLambdaDivPow 60 / 10 := by simp only [levelLambdaDivPow]; ring
  linarith

end ScaleParameters

namespace CanonicalScaleConditions
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {S : PrimeFrameData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem canonicalParameters_hasNegativeShearFamily (h : CanonicalScaleConditions S b C J t Q) :
    (canonicalParameters S b J t Q).hasNegativeShearFamily := by
  obtain ⟨-, -, hExistsFamily, hAdapted, hSupportProp, -⟩ := CoordinateTranslation.coordinate_translation_results
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPackProp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hScaleRep,
    -⟩ := TowerApproximation2.general_approximation_statements
  have hN := h.numerical_bounds
  obtain ⟨hParamBound, hScaleLower, -, htJ, hExpNegLeInv⟩ := h.base_scale_and_exp_bounds
  set K := canonicalParameters S b J t Q
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.Q_lower_bound : 1 ≤ Q)
  have hQPowLeT : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ hOneLeQ hi).trans h.t_lower_bound
  have hOneLeT4 : (1 : ℝ) ≤ t := by linarith
  have hKkEqQPow : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, canonicalParameters]
  have hKkLeT : (K.k : ℝ) ≤ t := hKkEqQPow ▸ hQPowLeT 122 (by norm_num)
  have hTwoLeKk : 2 ≤ K.k := hN.nodes.1
  have hKkPos : 0 < K.k := by omega
  have hJ1 : (1 : ℝ) ≤ J := hN.one_le_J
  have hNineLeJ : (9 : ℝ) ≤ J := by
    have := hN.Q_pow_sixty_le_J
    have := pow_le_pow_right₀ hOneLeQ (by norm_num : 1 ≤ 60)
    have : (100 : ℝ) ≤ Q := by exact_mod_cast h.Q_lower_bound
    simp only [K, canonicalParameters] at *
    linarith
  have hQPowLeParam : (K.Q : ℝ) ^ 61 ≤ K.lambdaScale :=
    (hQPowLeT 61 (by norm_num)).trans ((le_self_pow₀ hOneLeT4 (by norm_num)).trans hScaleLower)
  intro σ _ _ Z z α γ a y hRep
  have hfin : A.isFiniteBasic y := hRep.rep.1.1
  obtain ⟨F⟩ := hExistsFamily Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 hRep.hCoordFamily
    hRep.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    hKkPos hfin hRep.isSmallFiltration.1
  have hValid : ∀ s : ℕ, F.IsAdmissiblePair (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.fiber2 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hZGap : z γ + t ^ 2 ≤ z α := hRep.z_gap
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      mul_exp_le_rpow_neg_half hJ1 (by linarith) hKkLeT hExpNegLeInv (by linarith)
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      hRep.sum_le.trans ((hQPowLeT 28 (by norm_num)).trans (le_self_pow₀ hOneLeT4 (by norm_num)))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    have hKkLeTNine : (K.k : ℝ) ≤ t ^ 9 := hKkLeT.trans (le_self_pow₀ hOneLeT4 (by norm_num))
    have hKkLeTTen : (K.k : ℝ) ≤ t ^ 10 := hKkLeT.trans (le_self_pow₀ hOneLeT4 (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := CoordinateTranslation.fiber_transfer F S b C J t a _ _ _ (-(s : ℤ), 1) h.num h.largeScaleConditions
        h.n_pos
      hRep.ne hRep.hCoordFamily.1 hfin hRep.rep.2 hsum hRep.interlacingTails
      ⟨hKkPos, hKkLeTNine⟩ hKkLeTTen hρ hRep.isSmallFiltration.2 (hValid s) (height_neg_nat_le_rpow hNineLeJ s hs)
    have fib := hSupportProp F S (-(s : ℤ), 1) hfin (hValid s)
    have hScaledRep := hScaleRep S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hKkPos.ne' : (K.k : ℝ≥0) ≠ 0)] at hScaledRep
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine hPackProp S _ _ _ _ _ _ _ _ _ hScaledRep ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (ScaleParameters.error_add_sqrt_dim_div_k_le hN hQPowLeParam hKkEqQPow) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have hAdaptedZero : F.nodeIntegralSupportData.IsAdapted (0, 1) := by simpa [intPairToRat] using hAdapted F (0, 1) (by simpa using hValid 0)
    have hAdaptedNeg : F.nodeIntegralSupportData.IsAdapted (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [intPairToRat] using hAdapted F _ (hValid s)
    obtain ⟨c, hc1, hcProp, hc3⟩ := LocalDegreeBounds.local_degree_estimates.supportStepBound A d K.k F.nodeIntegralSupportData (-(s : ℤ)) u G
        L a₀ hTwoLeKk (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) hAdaptedZero hAdaptedNeg hL
    refine ⟨c, hc1, hcProp, ?_⟩
    have e0 : F.fiber2 (-((0 : ℕ) : ℤ), 1)        = F.nodeIntegralSupportData.eval2 (0, 1) :=
        by simp [CoordinateTranslation.TranslationFamily.fiber2,          intPairToRat]
    have hFiberEq : F.fiber2 (-(s : ℤ), 1) = F.nodeIntegralSupportData.eval2 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [CoordinateTranslation.TranslationFamily.fiber2,          intPairToRat, Int.cast_one]
    dsimp only
    rw [e0, hFiberEq]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.nodeIntegralSupportData.z v) = d.D y := fun v => by
      rw [F.zEq v]
      exact d.D_actOn (F.translation v) hfin
    have hTotalRadiusEq : F.nodeIntegralSupportData.totalRadius = K.k * K.ρ₀ := by
      simp only [LocalModels.Data2.totalRadius, F.radius_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have hPowLeRoot : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ hOneLeT4 (by omega)).trans htJ
    have htail := sq_mul_log_le_scale (by linarith) hKkPos hKkLeT hX hPowLeRoot hExpNegLeInv hJ1
    have hKJEq : K.J = J := rfl
    unfold LocalDegreeBounds.supportDefectBound
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hTotalRadiusEq,
      F.H_eq, hKJEq]
    linarith

end CanonicalScaleConditions

end ArithBounds.PrimeFrameApproximation
