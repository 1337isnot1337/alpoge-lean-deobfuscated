/- Reading edition
Shows that, for a differentiable function of the stated induced-character form, its
analytic order at 1/2 + iγ equals a decomposition-weighted sum of the induced character
values.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity
public import P.Zeta.A.AnalyticOrderFromLogDeriv
public import P.Zeta.R.RamifiedCorrectionForFrobeniusSeries
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem analytic_order_eq_sum_mul_induced_character (hR : galoisCharacterRealization) (hMI : inducedCharacterAverage) (D : LogDerivDecomposition (ZeroEstimates.frobeniusShare M)) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hFEq : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialIndicator ψ * Complex.exp (artinLogSeries (inducedCharacter H ψ) s))
    (γ : ℝ) :
    (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, D.weightedZeroMultiplicity γ g * inducedCharacter H ψ g := by
  classical
  obtain ⟨E, hEDifferentiable, hENeZero, -, -, hExpansionEq⟩ := LocalFactors.frobenius_series_logDeriv_identity hR H ψ
  have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hSumEqCardMul : ∑ g, inducedCharacter H ψ g = (Fintype.card Gal(M/ℚ) : ℂ) * (trivialIndicator ψ : ℂ) := by
    have h := hMI Gal(M/ℚ) H ψ
    rw [Nat.card_eq_fintype_card] at h
    have he : (trivialIndicator ψ : ℂ) = (Fintype.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, inducedCharacter H ψ g := by
      rw [h]
      by_cases hψ : ψ = 1 <;> simp [trivialIndicator, hψ]
    rw [he, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set b : D.idx → ℂ := fun k => ∑ σ, inducedCharacter H ψ σ * D.coef σ k with hb
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ (n : ℕ) (u X L' : ℂ), u ≠ 0 → X ≠ 0 →
      ((n : ℂ) * u ^ (n - 1) * 1 * X + u ^ n * (X * L')) / (u ^ n * X) = n / u + L' := by
    intro n u X L' hu hX
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_div]
      field_simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have hFNeZeroAndLogDeriv : ∀ s : ℂ, 1 < s.re →
      F s ≠ 0 ∧ deriv F s / F s = (trivialIndicator ψ : ℂ) / (s - 1) + deriv (artinLogSeries (inducedCharacter H ψ)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hL := LocalFactors.hasDerivAt_artinLogSeries (inducedCharacter H ψ) hs
    have hFEventuallyEq : F =ᶠ[nhds s] fun t => (t - 1) ^ trivialIndicator ψ * Complex.exp (artinLogSeries (inducedCharacter H ψ) t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun t ht => hFEq t ht)
    have h1 : HasDerivAt (fun t : ℂ => (t - 1) ^ trivialIndicator ψ)
        ((trivialIndicator ψ : ℂ) * (s - 1) ^ (trivialIndicator ψ - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).pow (trivialIndicator ψ)
    have hG : HasDerivAt (fun t => (t - 1) ^ trivialIndicator ψ * Complex.exp (artinLogSeries (inducedCharacter H ψ) t)) _ s :=
      h1.mul hL.differentiableAt.hasDerivAt.cexp
    have hX : Complex.exp (artinLogSeries (inducedCharacter H ψ) s) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [hFEq s hs]
      exact mul_ne_zero (pow_ne_zero _ hs1) hX
    · rw [hFEventuallyEq.deriv_eq, hG.deriv, hFEq s hs]
      exact key _ _ _ _ hs1 hX
  have hFE : ∀ s : ℂ, 1 < s.re → deriv (F * E) s / (F * E) s =
      ∑ k, b k * (deriv (D.fn k) s / D.fn k s) + (fun _ => (0 : ℂ)) s := by
    intro s hs
    obtain ⟨hF0, hLogDerivF⟩ := hFNeZeroAndLogDeriv s hs
    have hEsNeZero : E s ≠ 0 := hENeZero s (by linarith)
    have hsplit : deriv (F * E) s / (F * E) s = deriv F s / F s + deriv E s / E s := by
      rw [deriv_mul (hF s) (hEDifferentiable s), Pi.mul_apply]
      field_simp
    have hD : ∀ σ, frobeniusLogSeries σ s = 1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
      fun σ => (D.seriesHasSum σ s hs).tsum_eq
    have hsum := hExpansionEq s hs
    simp only [hD] at hsum
    have h1 : ∑ σ, inducedCharacter H ψ σ * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s)) =
        (∑ σ, inducedCharacter H ψ σ) * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) -
          ∑ k, b k * (deriv (D.fn k) s / D.fn k s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, hb]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hc : ((Fintype.card Gal(M/ℚ) : ℂ) * (trivialIndicator ψ : ℂ)) *
        (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) = (trivialIndicator ψ : ℂ) / (s - 1) := by
      field_simp
    rw [h1, hSumEqCardMul, hc] at hsum
    rw [hsplit, hLogDerivF]
    linear_combination hsum
  have hz : (0 : ℝ) < (1 / 2 + γ * Complex.I : ℂ).re := by simp
  have hOrderSumEq := analyticOrder_eq_sum_of_log_deriv (F * E) D.fn b (fun _ => 0) (hF.mul hEDifferentiable) D.hDifferentiable
    (differentiableOn_const 0)
    (fun s hs => mul_ne_zero (hFNeZeroAndLogDeriv s hs).1 (hENeZero s (by linarith)))
    (fun k s hs => D.hNonvanish k s (by linarith)) hFE _ hz
  have hEAnalyticAt : AnalyticAt ℂ E (1 / 2 + γ * Complex.I) := hEDifferentiable.analyticAt _
  have hFa : AnalyticAt ℂ F (1 / 2 + γ * Complex.I) := hF.analyticAt _
  have hmul : analyticOrderNatAt (F * E) (1 / 2 + γ * Complex.I) =
      analyticOrderNatAt F (1 / 2 + γ * Complex.I) := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul hFa hEAnalyticAt,
      hEAnalyticAt.analyticOrderAt_eq_zero.mpr (hENeZero _ hz), add_zero]
  rw [← hmul, hOrderSumEq]
  simp only [hb, LogDerivDecomposition.weightedZeroMultiplicity, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

end ZetaTheory.AuxiliaryInterpolation
