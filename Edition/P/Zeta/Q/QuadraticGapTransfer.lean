/- Reading edition
Proves an algebraic inequality bounding a quadratic gap expression in K and η by λ² times
the corresponding expression in P and P′ plus a linear error term.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Auxiliary.G.GenericFiberLimitsAndJetPairings
public import P.Auxiliary.S.SaturatedFiltrationLocalPairing
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels MetricCone

theorem gram_defect_upper_bound {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) {ϱ : ℝ} (hGammaLe10 : ∀ v, norm2 (F.E.z v) ≤ ϱ) :
    F.gramDefect ≤ (k * ϱ - norm2 (F.E.supportFiltration.eval2 ((1 : ℚ), 0))) * norm2 (F.E.supportFiltration.eval2 ((1 : ℚ), 0)) +
      (k * ϱ - norm2 (F.E.supportFiltration.eval2 ((1 : ℚ), 0))) ^ 2 / (2 * k) := by
  have hTwoLeKReal : (2 : ℝ) ≤ k := by exact_mod_cast F.two_le
  have hKPosReal : (0 : ℝ) < k := by linarith
  have hGenericFiberNormEq : ∀ s : ℚ, norm2 (F.E.supportFiltration.eval2 (s, 1)) = norm2 (F.E.supportFiltration.eval2 ((1 : ℚ), 0)) := fun s => by
    rw [F.E.supportFiltration.norm_genericFiber_eq_sqrt_pairing (p := (s, 1)) (by simp), F.E.supportFiltration.norm_genericFiber_eq_sqrt_pairing (p := ((1 : ℚ), 0)) (by simp)]
  have hSelfEqFiberNormSq : F.E.supportFiltration.genericInner F.E.supportFiltration = norm2 (F.E.supportFiltration.eval2 ((1 : ℚ), 0)) ^ 2 :=
    F.E.supportFiltration.generic_self_eq_fiber_norm_sq (p := ((1 : ℚ), 0)) (by simp)
  set η' := norm2 (F.E.supportFiltration.eval2 ((1 : ℚ), 0)) with hHalf
  have hEtaLower5 : 0 ≤ η' := normOf_nonneg _
  have hZNormNonneg : ∀ v, 0 ≤ norm2 (F.E.z v) := fun v => normOf_nonneg _
  have hip : ∀ v, pairing2 (F.E.z v) (F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)) ≤ ϱ * η' := fun v => by
    refine (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans ?_)
    rw [hGenericFiberNormEq]
    exact mul_le_mul_of_nonneg_right (hGammaLe10 v) hEtaLower5
  have hsq : ∀ v, norm2 (F.E.z v) ^ 2 ≤ ϱ ^ 2 := fun v => pow_le_pow_left₀ (hZNormNonneg v) (hGammaLe10 v) 2
  have hs1 : ∑ v, pairing2 (F.E.z v) (F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)) ≤ k * (ϱ * η') := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp
  have hSumNormSqLe : ∑ v, norm2 (F.E.z v) ^ 2 ≤ k * ϱ ^ 2 := by
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    simp
  have hc : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hKPosReal]
    linarith
  have t1 := mul_le_mul_of_nonneg_left hs1 hc
  have t2 : 1 / 2 * ∑ v, norm2 (F.E.z v) ^ 2 ≤ 1 / 2 * (k * ϱ ^ 2) := by linarith
  have hQuadraticIdentity : (1 - 1 / (k : ℝ)) * (k * (ϱ * η')) - (1 - 1 / (2 * k : ℝ)) * η' ^ 2 + 1 / 2 * (k * ϱ ^ 2) =
      (k * ϱ - η') * η' + (k * ϱ - η') ^ 2 / (2 * k) := by
    field_simp
    ring
  simp only [Probabilistic.UniformNodeData.gramDefect]
  rw [hSelfEqFiberNormSq]
  linarith

theorem quadratic_gap_transfer_le {k lam P P' E₁ E₂ K η' : ℝ} (hk : 1 ≤ k) (hLamLowerBound : 0 ≤ lam) (hP' : 3 / 4 * P ≤ P') (hPPrimeLe : P' ≤ P)
    (hEOneNonneg2 : 0 ≤ E₁) (hETwoNonneg : 0 ≤ E₂) (hEtaLower5 : 0 ≤ η') (hEtaMem5 : η' ≤ K) (hK : K ≤ lam * P + E₁) (hη : lam * P' - E₂ ≤ η') :
    (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤
      lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) + 4 * (E₁ + E₂) * (lam * P + E₁ + E₂) := by
  have hP0 : 0 ≤ P := by linarith
  have hPPrimeNonneg : 0 ≤ P' := by linarith
  have hLamMulPNonneg : 0 ≤ lam * P := mul_nonneg hLamLowerBound hP0
  have hTwoKPos : 0 < 2 * k := by linarith
  have hTwoKNeZero : (2 * k) ≠ 0 := hTwoKPos.ne'
  set E := E₁ + E₂ with hE
  have hENonneg : 0 ≤ E := by linarith
  have hLamSqTermNonneg : 0 ≤ lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) :=
    mul_nonneg (sq_nonneg lam) (add_nonneg (mul_nonneg (by linarith) hPPrimeNonneg) (div_nonneg (sq_nonneg _) hTwoKPos.le))
  have hEMulSumNonneg : 0 ≤ E * (lam * P + E₁ + E₂) := mul_nonneg hENonneg (by linarith)
  by_cases hCaseLe : lam * P + E₁ ≤ 2 * (lam * P' - E₂)
  · set m := lam * P' - E₂ with hm
    have hm0 : 0 ≤ m := by linarith
    have hKLeTwiceM : K ≤ 2 * m := hK.trans hCaseLe
    have h1 : (η' - m) * (K - η' - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (η' - m) * (2 * K - η' - m) / (2 * k) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hTwoKPos.le
    have key : (K - η') * η' + (K - η') ^ 2 / (2 * k) - ((K - m) * m + (K - m) ^ 2 / (2 * k)) =
        (η' - m) * (K - η' - m) - (η' - m) * (2 * K - η' - m) / (2 * k) := by
      field_simp
      ring
    have s1 : (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤ (K - m) * m + (K - m) ^ 2 / (2 * k) := by linarith
    set D₀ := lam * (P - P') + E with hDZeroDef2
    have hKSubMNonneg : 0 ≤ K - m := by linarith
    have hKSubMLeDZero : K - m ≤ D₀ := by linarith
    have s2 : (K - m) * m ≤ D₀ * m := mul_le_mul_of_nonneg_right hKSubMLeDZero hm0
    have hKSubMSqDivLe : (K - m) ^ 2 / (2 * k) ≤ D₀ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hKSubMNonneg hKSubMLeDZero 2) hTwoKPos.le
    have hD0 : 0 ≤ D₀ := hKSubMNonneg.trans hKSubMLeDZero
    have hDZeroMulMLe : D₀ * m ≤ D₀ * (lam * P') := mul_le_mul_of_nonneg_left (by linarith) hD0
    have hx : 0 ≤ 2 * (lam * (P - P')) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hLamLowerBound (by linarith))) hENonneg) (sq_nonneg E)
    have hDZeroSqDivExpand : D₀ ^ 2 / (2 * k) =
        (lam * (P - P')) ^ 2 / (2 * k) + (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) := by
      rw [hDZeroDef2]; ring
    have hErrorDivTwoKLeHalf : (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) ≤ (2 * (lam * (P - P')) * E + E ^ 2) / 2 :=
      div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    have hLamSqFactor : (lam * (P - P')) ^ 2 / (2 * k) = lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    have hDZeroMulLamPPrimeExpand : D₀ * (lam * P') = lam ^ 2 * ((P - P') * P') + E * (lam * P') := by rw [hDZeroDef2]; ring
    have hErrorSumBound : E * (lam * P') + (2 * (lam * (P - P')) * E + E ^ 2) / 2 ≤ E * (lam * P + E₁ + E₂) := by
      have : E ^ 2 = E * E := sq E
      nlinarith
    have hLamSqIdentity : lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) =
        lam ^ 2 * ((P - P') * P') + lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    linarith
  · push_neg at hCaseLe
    have hLamMulThreeQuartersLe : lam * (3 / 4 * P) ≤ lam * P' := mul_le_mul_of_nonneg_left hP' hLamLowerBound
    have hKLeFourE : K ≤ 4 * E := by linarith
    have hK0 : 0 ≤ K := hEtaLower5.trans hEtaMem5
    have t1 : (K - η') ^ 2 / (2 * k) ≤ (K - η') ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have t2 : (K - η') * η' + (K - η') ^ 2 / 2 ≤ K ^ 2 / 2 := by nlinarith
    have hKSqUpper : K ^ 2 ≤ 4 * E * (lam * P + E₁ + E₂) := by nlinarith
    nlinarith

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
