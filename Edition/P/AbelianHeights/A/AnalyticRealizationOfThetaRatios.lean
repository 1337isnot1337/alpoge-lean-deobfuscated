/- Reading edition
Proves that analytic evaluation of the function-field model is compatible with theta
ratios. Generators evaluate near the base locus to theta quotients, and polynomial
expressions evaluate termwise.
-/

module
public import P.AbelianHeights.T.ThetaWronskianRelationStatements
import P.AbelianHeights.T.ThetaFunctionFieldRealization
import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
import P.AbelianHeights.A.AnalyticThetaPolynomialEvaluation
import P.AbelianHeights.A.AnalyticZeroSetsAreNull

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter ThetaFunctionField

private theorem product_compatibility_of_source_siegel {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (hτ : sourceSiegel τ)
    (hρ : isThetaRealization L i τ M F ρ) : AnalyticThetaCone i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (analyticOnNhd_theta_series2 g M τ hτ c).differentiableOn
  aeEvalNe Q hQ :=
    theta_poly_analytic_consequence analyticOnNhd_theta_series2 analytic_zero_set_null g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}

private theorem generator_eval_eventually_theta_ratio (hS : AnalyticThetaCone i τ ρ) (c : ThetaCharacteristic g M) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (thetaRatio2 hM ρ c) z =
      thetaSeries M τ z c / thetaSeries M τ z (zeroCharacteristic hM) := by
  by_cases h0 : ρ (X (zeroCharacteristic hM)) = 0
  · have hOneNe : ρ (1 : MvPolynomial (ThetaCharacteristic g M) L) ≠ 0 := by simp
    have hr : ((thetaRatio2 hM ρ c : thetaFunctionField hM ρ) : F) = ρ            0 / ρ 1 := by
      change ρ (X c) / ρ (X (zeroCharacteristic hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [eventually_realize_eq_div hS hOneNe hr] with z hz
    have hθ : thetaSeries M τ z (zeroCharacteristic hM) = 0 := by
      simpa [thetaPolynomialEval2, evalThetaPolynomial] using thetaPolyFun_eq_zero_of_ker hS.cone               h0 z
    change realizeFieldElement i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [thetaPolynomialEval2, evalThetaPolynomial]
  · have hr : ((thetaRatio2 hM ρ c : thetaFunctionField hM ρ) : F) =
        ρ (X c) / ρ (X (zeroCharacteristic hM)) := rfl
    filter_upwards [eventually_realize_eq_div hS h0 hr] with z hz
    change realizeFieldElement i τ ρ _ z = _
    rw [hz.2]
    simp [thetaPolynomialEval2, evalThetaPolynomial]

private theorem aeval_eval_eventually_eq (hS : AnalyticThetaCone i τ ρ) {ι : Type}
    (k : ι → thetaFunctionField hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in conullOpenFilter g,
      realizeSubfieldElement i τ (aeval k P) z = eval₂ i (fun j => realizeSubfieldElement i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_realize_algebraMap (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, eventually_realize_add hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, eventually_realize_mul hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem analytic_realization_compatible : thetaEvalCompatible := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := product_compatibility_of_source_siegel hτ hρ
  exact ⟨fun c => ae_of_eventually_conullOpen (generator_eval_eventually_theta_ratio hS c),
    fun ι _ P k => ae_of_eventually_conullOpen (aeval_eval_eventually_eq hS k P)⟩

end ArithmeticCore.AbelianHeights2
