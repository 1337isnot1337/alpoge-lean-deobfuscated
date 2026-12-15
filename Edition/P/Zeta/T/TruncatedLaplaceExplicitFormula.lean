/- Reading edition
Relates truncated Laplace and Fourier transforms through conjugation and imaginary
arguments, shows twisted correlations give squared norms, and expresses the damped prime
sum functional through a main term and an explicit-formula pairing.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.Zeta.P.PrimePowerCorrelationSums
public import P.Zeta.P.PrimeSumAsVerticalIntegral
public import P.Zeta.V.VerticalLineIntegrals
public import P.Zeta.C.CriticalLineContourShift

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace TruncatedTransforms

open ExplicitFormula

theorem intervalIntegral_conj2 (T : ℝ) (f : ℝ → ℂ) :
    (∫ u in (0 : ℝ)..T, starRingEnd ℂ (f u)) = starRingEnd ℂ (∫ u in (0 : ℝ)..T, f u) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem truncatedLaplace_imag_eq_truncFourier (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    truncatedLaplace T F (t * I) = truncFourier T F t := by
  unfold truncatedLaplace truncFourier
  congr 1
  funext u
  ring_nf

theorem truncatedLaplace_neg_imag_eq_conj (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    truncatedLaplace T F (-(t * I)) = starRingEnd ℂ (truncFourier T F t) := by
  unfold truncatedLaplace truncFourier
  rw [← intervalIntegral_conj2]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem sum_twistedCorrelation_eq_product (T : ℝ) (F : G → ℝ → ℝ) (z : ℂ) :
    ∑ σ : G, twistedCorrelationTransform T F σ z =
      (∑ τ : G, truncatedLaplace T (F τ) z) * ∑ τ : G, truncatedLaplace T (F τ) (-z) := by
  unfold twistedCorrelationTransform
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem sum_twistedCorrelation_imag_eq_normSq (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, twistedCorrelationTransform T F σ (t * I) = ((‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_twistedCorrelation_eq_product]
  simp only [truncatedLaplace_imag_eq_truncFourier, truncatedLaplace_neg_imag_eq_conj, ← map_sum, Complex.mul_conj']
  push_cast
  ring

theorem coef_sum_twistedCorrelation_eq_partner (D : LogDerivDecomposition sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, D.coef σ k * twistedCorrelationTransform T F σ (t * I) = D.weightedGroupCorrelation T k F F t := by
  simp only [twistedCorrelationTransform, LogDerivDecomposition.weightedGroupCorrelation, truncatedLaplace_imag_eq_truncFourier, truncatedLaplace_neg_imag_eq_conj]

theorem partner_orientation_im_eq_zero (D : LogDerivDecomposition sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    (D.weightedGroupCorrelation T k F F t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [LogDerivDecomposition.weightedGroupCorrelation, map_sum, map_mul, Complex.conj_conj, ← D.coefInv]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

theorem truncatedLaplace_real_eq_ofReal (T : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    truncatedLaplace T F r = ((∫ u in (0 : ℝ)..T, F u * Real.exp (r * u) : ℝ) : ℂ) := by
  unfold truncatedLaplace
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext u
  push_cast
  ring_nf

theorem twisted_sum_logDeriv_expand (D : LogDerivDecomposition sh) {T : ℝ} (F : G → ℝ → ℝ) (δ t : ℝ) :
    (∑ σ : G, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∑ σ : G, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [logDeriv_apply]
  rw [show (2 + (t : ℂ) * I - 1) = 2 - 1 + t * I by ring, one_div ((Fintype.card G : ℂ) * _),
    mul_inv]
  ring

end TruncatedTransforms

open ExplicitFormula TruncatedTransforms in
theorem LogDerivDecomposition.primeSumFunctional_explicit_formula (D : LogDerivDecomposition sh) (hFieldResult : ZeroEstimates.isShareSystem sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) :
    primeSumFunctional sh 0 T δ (expHalfTwist F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.explicitFormulaPairing T δ F := by
  have e1 := (hasSum_prime_power_terms (δ := δ) hT hF sh).unique
    (hasSum_eq_vertical_integral D hFieldResult hT hF)
  have hContourShift := fun σ => vertical_difference_eq_residue hT hF σ (b := 1 / 2 + δ) (c0 := 1 / 2 + δ) (c1 := 2)
    (by linarith) (by norm_num)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sub_self, zero_add] at hContourShift
  have hL2 : ∀ σ k, Integrable fun t : ℝ =>
      twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (2 + t * I) := by
    intro σ k
    simpa using integrable_transform_mul_logDeriv D hT hδ hδ1 hF σ k (c := 2) (by linarith) le_rfl
  have hIntegrable : ∀ σ k, Integrable fun t : ℝ =>
      twistedCorrelationTransform T F σ (t * I) * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro σ k
    have := integrable_transform_mul_logDeriv D hT hδ hδ1 hF σ k (c := 1 / 2 + δ) le_rfl (by linarith)
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] at this
    exact this
  have hSumIntegrable : Integrable fun t : ℝ => ∑ σ : G, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    refine (integrable_finset_sum Finset.univ fun σ _ =>
      integrable_finset_sum Finset.univ fun k _ => (hL2 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsplit := fun t => twisted_sum_logDeriv_expand D (T := T) F δ t
  have e2 : (∫ t : ℝ, ∑ σ : G, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, ∫ t : ℝ, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∫ t : ℝ, ∑ σ : G, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    simp_rw [hsplit]
    rw [integral_sub ((integrable_finset_sum _ fun σ _ => (hContourShift σ).1).div_const _) hSumIntegrable,
      integral_div, integral_finset_sum _ fun σ _ => (hContourShift σ).1]
  have hResidue := contour_shift_to_critical_strip D hT hδ hδ1 hF
  have hContourEq : 1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) -
      1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        twistedCorrelationTransform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) =
      ∑ σ : G, twistedCorrelationTransform T F σ (1 - (1 / 2 + δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (hContourShift σ).2.2
  have hIntegralEq : ∑ σ : G, ∫ t : ℝ, twistedCorrelationTransform T F σ (t * I) / (1 / 2 + δ - 1 + t * I) =
      ∫ t : ℝ, ∑ σ : G, twistedCorrelationTransform T F σ (t * I) / (1 / 2 + δ - 1 + t * I) :=
    (integral_finset_sum _ fun σ _ => (hContourShift σ).2.1).symm
  have hC : (primeSumFunctional sh 0 T δ (expHalfTwist F) : ℂ) =
      (∑ σ : G, twistedCorrelationTransform T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) +
        1 / (2 * (Real.pi : ℂ)) * (∫ t : ℝ,
          (∑ σ : G, twistedCorrelationTransform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
            (Fintype.card G : ℂ)) -
        1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ∑ σ : G, twistedCorrelationTransform T F σ (t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    rw [integral_div, ← hIntegralEq]
    linear_combination e1 + 1 / (2 * (Real.pi : ℂ)) * e2 - 1 / (2 * (Real.pi : ℂ)) * hResidue +
      hContourEq / (Fintype.card G : ℂ)
  have hres : (∑ σ : G, twistedCorrelationTransform T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) =
      (((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) /
          Fintype.card G : ℝ) : ℂ) := by
    rw [sum_twistedCorrelation_eq_product, show (1 : ℂ) - (1 / 2 + δ) = ((1 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg]
    simp only [truncatedLaplace_real_eq_ofReal, neg_mul]
    push_cast
    ring
  have hIntegrableAverage : Integrable fun t : ℝ =>
      (∑ σ : G, twistedCorrelationTransform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) / (Fintype.card G : ℂ) :=
    (integrable_finset_sum _ fun σ _ => (hContourShift σ).2.1).div_const _
  have hmid : (∫ t : ℝ,
      (∑ σ : G, twistedCorrelationTransform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
        (Fintype.card G : ℂ)).re =
      ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
        ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 / Fintype.card G := by
    have h := integral_re hIntegrableAverage
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    rw [← Finset.sum_div, sum_twistedCorrelation_imag_eq_normSq,
      show (1 / 2 + (δ : ℂ) - 1 + t * I) = 1 / 2 + δ + t * I - 1 by ring,
      show ((‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 : ℝ) : ℂ) / (1 / 2 + δ + t * I - 1) /
          (Fintype.card G : ℂ) =
        ((‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 / Fintype.card G : ℝ) : ℂ) *
          (1 / 2 + δ + t * I - 1)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have hPointwiseEq : ∀ t : ℝ, (∑ σ : G, twistedCorrelationTransform T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)) =
      ∑ k, D.weightedGroupCorrelation T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    simp only [← coef_sum_twistedCorrelation_eq_partner, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hPL : ∀ k, Integrable fun t : ℝ =>
      D.weightedGroupCorrelation T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro k
    refine (integrable_finset_sum Finset.univ fun σ _ => (hIntegrable σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [← coef_sum_twistedCorrelation_eq_partner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hIntegralSum : (∫ t : ℝ, ∑ σ : G, twistedCorrelationTransform T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)).re = D.explicitFormulaPairing T δ F := by
    simp_rw [hPointwiseEq]
    rw [integral_finset_sum _ fun k _ => hPL k, Complex.re_sum]
    unfold LogDerivDecomposition.explicitFormulaPairing
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := integral_re (hPL k)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    simp only [LogDerivDecomposition.reLogDerivOnShiftedLine, Complex.mul_re, partner_orientation_im_eq_zero, zero_mul, sub_zero]
    ring
  have hRe := congrArg Complex.re hC
  rw [hres] at hRe
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hRe
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hIntegralSum, hmid] at hRe
  exact hRe

end ZetaTheory
