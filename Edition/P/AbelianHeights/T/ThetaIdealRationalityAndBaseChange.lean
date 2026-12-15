/- Reading edition
Proves theta ideals are defined over number fields containing M²-th roots of unity once
the level is divisible by a positive growth parameter, and derives eventual base change
and conditional height bounds.
-/

import P.Periods.T.ThetaIdealDescentAndConjugation
import P.Periods.A.AlgebraicConstantsInThetaRatioFields
import P.AbelianHeights.T.TopFormHeightOverThetaFields
import P.AbelianHeights.T.ThetaFunctionFieldDescent

namespace ArithmeticCore.AbelianHeights2

open PeriodLatticeRealization Module NumberField

theorem theta_ideal_and_constant_rationality : ThetaIdealAndConstantRationality := by
  intro g M hM hd
  have hL : reductionConstant g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M :=
    (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := exists_uniform_degree_bound hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨theta_ideal_descent_and_conjugation hM.ne' hd,
    fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact mem_range_of_isAlgebraic2 hM h hρ (theta_ideal_descent_and_conjugation hM.ne' hd τ h L i y hy hζ).1
    (is_algebraic_of_ae_constant_ratio hM (even_iff_two_dvd.2 (.trans (by decide) h₄))
      (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

theorem scaled_growth_parameter_pos (g : ℕ) : 0 < levelBound5 g := by
  unfold levelBound5 reductionConstant twiceFactorialPeriodBound
  positivity

theorem theta_ideal_defined_over_of_embedding {g M : ℕ} (hM : 0 < M) (hd : levelBound5 g ∣ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : ThetaCharacteristic g M → L) (hy : isScaledEmbedding i (thetaConstant M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) : thetaIdealDefinedOver L i τ M :=
  ((theta_ideal_and_constant_rationality g M hM hd).1 τ hτ L i y hy hζ).1

theorem constant_functions_rational {g M : ℕ} (hM : 0 < M) (hd : levelBound5 g ∣ M) :
    constantFunctionsRational g M hM :=
  (theta_ideal_and_constant_rationality g M hM hd).2

def ThetaRealizationHeightBound : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ,
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      finrank ℚ L = d → isScaledEmbedding i (thetaConstant M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          m.relFaltingsHeight2 ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

theorem theta_realization_height_of_form_bound (h : formHeightDiscriminantBound) :
    ThetaRealizationHeightBound := by
  intro g ε hε
  obtain ⟨M₀, hM0Pos, hM⟩ := h g ε hε
  refine ⟨M₀ * levelBound5 g, Nat.mul_pos hM0Pos (scaled_growth_parameter_pos g), fun M hM' hd d => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM' ((dvd_mul_right _ _).trans hd) d
  exact ⟨C, fun τ hτ L _ _ i y hyProp hy hζ F _ _ ρ hρ m hm =>
    hC τ hτ L i y hyProp hy hζ
      (theta_ideal_defined_over_of_embedding hM' ((dvd_mul_left _ _).trans hd) hτ L i y hy hζ)
      F ρ hρ m hm⟩


theorem theta_ideal_base_change_eventually : ThetaIdealBaseChangeEventually :=
  fun g => ⟨levelBound5 g, scaled_growth_parameter_pos g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (theta_ideal_defined_over_of_embedding hM hd hτ L i y hy hζ).ge⟩

end ArithmeticCore.AbelianHeights2
