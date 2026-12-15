/- Reading edition
Combines a finite-support bound, nonvanishing of local log norms, and a local-to-global
height criterion to show regular theta models of abelian varieties have a finite real
relative Faltings height.
-/

module
public import P.AbelianHeights.F.FinLogNormBoundAssembly
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

def finLogNormNeBotStatement : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∀ w, m.finLogNorm2 w ≠ ⊥

def relHeightFiniteStatement : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∃ h : ℝ, m.relFaltingsHeight2 = (h : EReal)

def heightFiniteOfLocalBounds : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g),
    m.Regular2 → (∀ w, m.finLogNorm2 w ≠ ⊥) →
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.finLogNorm2 w ≤ (normalizedLogAbs2 w w c : EReal)) →
    (Function.support m.finLogNorm2).Finite → ∃ h : ℝ, m.relFaltingsHeight2 = (h : EReal)

theorem rel_height_finite_of_inputs (hB : finLogNormUpperBoundAndFiniteSupport) (hBase9 : finLogNormNeBotStatement)
    (hH : heightFiniteOfLocalBounds) : relHeightFiniteStatement := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hB g
  obtain ⟨M₂, hM₂, hC⟩ := hBase9 g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  obtain ⟨hc, hfin⟩ := hA M hM d₁ τ hτ L i y hy hζ hD F ρ hρ m hm
  exact hH g L _ m hm (hC M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm) hc hfin

theorem rel_height_finite_of_all_inputs (indepAux : thetaFunctionNonvanishing) (h₃ : thetaCoordinateNonvanishingReduction)
    (h₄ : valuationChartCoverReduction) (h₆ : chartLogSpanReduction) (h₇ : finiteLogCoverReduction)
    (h₈ : ∀ g, @logLatticeOfFiniteCover g) (h₉ : ∀ g, @finLogNormBoundOfLogLattice g) (hAn : ThetaSeriesAnalyticity)
    (hNull : analyticZeroSetNull) (baseInput10 : thetaRatioJacobianNonzero) (indepInput : idealZerosAreThetaPoints)
    (sumExpansion : aeRelationsAlgebraic) (hPrior : locallyAnalyticQuotient) (closureInput : regularModelJacobianConstant)
    (hIndepAux12 : aeNonzero_of_analytic) (hModelInput2 : wedgeJacobian_of_analytic) (hPointBoundsOfIndep : pointEval_of_inputs)
    (hInitialData : analyticMemChart_of_inputs) (assembleStep : chartWedge_of_analytic)
    (hUnitAux3 : wedgesUnit_of_analytic) (finish2 : regularForm_of_wedgesUnit)
    (hFinLogNormNonneg : finLogNormEventuallyNonnegative) (h₁₁ : ∀ g, @finiteSupportOfFinLogNormBounds g)
    (hBase9 : finLogNormNeBotStatement) (hH : heightFiniteOfLocalBounds) : relHeightFiniteStatement :=
  rel_height_finite_of_inputs
    (bound_and_finite_support_of_regular
      (regular_form_bound_of_reductions indepAux h₃ h₄
        (regular_form_chart_expansion2 indepAux hAn hNull baseInput10 indepInput sumExpansion hPrior closureInput hIndepAux12 hModelInput2
          hPointBoundsOfIndep hInitialData assembleStep hUnitAux3 finish2) h₆ h₇ h₈ h₉)
      hFinLogNormNonneg h₁₁)
    hBase9 hH

end ArithmeticCore.AbelianHeights2
