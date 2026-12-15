/- Reading edition
Formulates bounds for distinct modular translates of meromorphic functions with integral
q-expansions and reductions to logarithmic period class bounds using restricted Eisenstein
series.
-/

module
public import P.Consequences.E.EichlerPeriodsAndModularDegreeBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def lowerUnipotent3 (M : ℕ) : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ), 1], by simp [Matrix.det_fin_two]⟩

def hasIntegralMeromorphicQExpansion (w : ℍ → ℂ) : Prop :=
  ∃ (u : ℂ → ℂ) (b : ℕ → ℤ), MeromorphicOn u (Metric.ball 0 1) ∧
    (∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ)) ∧
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (u q)

def ModularTranslateCountBound2 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → hasIntegralMeromorphicQExpansion w →
    (∀ τ : ℍ, w (lowerUnipotent3 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def CircleBoundOfModularDomination : Prop :=
  ∀ (M e : ℕ) (Y S K : ℝ) (G : ℂ → ℂ), 1 ≤ M → 0 < Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) → 1 ≤ K →
    AnalyticOnNhd ℂ G (Metric.closedBall 0 (exp (-2 * π * Y))) → 1 ≤ ‖G 0‖ →
    (∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ S) →
    (∀ τ : ℍ, τ.im = Y → |M * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ))‖) →
      2 * π * e * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤ log S + 2 * Y * log K

def IntegralSeriesRelationBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (e : ℕ) (S : ℝ) (a : ι → PowerSeries ℤ) (B : PowerSeries ℂ), 1 ≤ e →
    2 * e ≤ Fintype.card ι → 1 ≤ S → PowerSeries.constantCoeff B = 1 →
    (∀ i, ∀ j < e, ‖PowerSeries.coeff j (B * (a i).map (Int.castRingHom ℂ))‖ ≤ S) →
      ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ 3 * Fintype.card ι * S) ∧
        ∀ j < e, PowerSeries.coeff j (∑ i, c i • a i) = 0

def EisensteinCountableZeros : Prop :=
  ∃ (C : ℝ) (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def MeromorphicDiskEstimate : Prop :=
  ∀ (u : ℂ → ℂ) (r : ℝ), MeromorphicOn u (Metric.ball 0 1) → AnalyticAt ℂ u 0 → r < 1 →
    ∃ (B : Polynomial ℂ) (A : ℂ → ℂ), B.eval 0 = 1 ∧ AnalyticOnNhd ℂ A (Metric.closedBall 0 r) ∧
      ∀ q : ℂ, ‖q‖ ≤ r → B.eval q ≠ 0 → A q = B.eval q * u q

def TranslateBoundOfPolynomialRelation : Prop :=
  ∀ (w : ℍ → ℂ) (m k : ℕ) (γ : Fin m → SL(2, ℤ)) (P : Fin m → ℍ → ℂ),
    (∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) = ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ k * P i τ) →
    ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
    {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}.Countable → ¬ {τ : ℍ | ∀ i, P i τ = 0}.Countable

def ModularPowerSeriesIndependence : Prop :=
  CircleBoundOfModularDomination → IntegralSeriesRelationBound → EisensteinCountableZeros → MeromorphicDiskEstimate → TranslateBoundOfPolynomialRelation → ModularTranslateCountBound2

def PairedModularTranslateCountBound : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → hasIntegralMeromorphicQExpansion w → hasIntegralMeromorphicQExpansion w' →
    (∀ τ : ℍ, w (lowerUnipotent3 M • τ) = w τ) → (∀ τ : ℍ, w' (lowerUnipotent3 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def PairedModularOrbitBound : Prop := ModularTranslateCountBound2 → PairedModularTranslateCountBound

noncomputable def restrictedEisensteinSeries (M : ℕ) (τ : ℍ) : ℂ :=
  ∑' v : {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}, EisensteinSeries.eisSummand 4 v τ

def RestrictedEisensteinIntegralQExp : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ M : ℕ, 5 ≤ M → ∃ b : ℕ → ℤ, ∀ τ : ℍ,
    HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (κ * restrictedEisensteinSeries M τ)

def GammaOneEisensteinCharacterization : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∀ γ : SL(2, ℤ),
    restrictedEisensteinSeries M ∣[(4 : ℤ)] γ = restrictedEisensteinSeries M ↔ γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M

def GammaOneSeparatingFunctionExists : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∃ w : ℍ → ℂ, hasIntegralMeromorphicQExpansion w ∧ (∀ γ ∈ Gamma1 M, ∀ τ, w (γ • τ) = w τ) ∧
    ∀ γ : SL(2, ℤ), γ ∉ Gamma1 M → -γ ∉ Gamma1 M → {τ : ℍ | w (γ • τ) = w τ}.Countable

def EisensteinQuotientCriterion : Prop := RestrictedEisensteinIntegralQExp → GammaOneEisensteinCharacterization → GammaOneSeparatingFunctionExists

def GammaOneCosetLowerBound : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ s : Finset SL(2, ℤ), M ^ 2 ≤ 8 * s.card ∧
    ∀ σ ∈ s, ∀ σ' ∈ s, (σ * σ'⁻¹ ∈ Gamma1 M ∨ -(σ * σ'⁻¹) ∈ Gamma1 M) → σ = σ'

def ReciprocalYTranslationProperties : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), Meromorphic (uniformizedNegInverseY W L) ∧
    (∀ l ∈ L.lattice, ∀ z, uniformizedNegInverseY W L (z + l) = uniformizedNegInverseY W L z) ∧
    ∀ l ∉ L.lattice, {z | uniformizedNegInverseY W L (z + l) = uniformizedNegInverseY W L z}.Countable

def PeriodClassCountBound : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    satisfiesWeierstrassRecurrence W a → hasIntegralQCoefficients f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, eichlerIntegral a (δ i • I) - eichlerIntegral a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def PeriodClassCountOfTranslateBounds : Prop :=
  PairedModularTranslateCountBound → GammaOneSeparatingFunctionExists → GammaOneCosetLowerBound → ReciprocalYTranslationProperties → eichlerNegInverseYIntegralExpansion → EichlerPeriodStatement →
    PeriodClassCountBound

def PeriodModularSymbolBound : Prop := PeriodClassCountBound → boundedGammaZeroPeriodTransfer → EichlerPeriodStatement → logarithmicPeriodMultiplierBound

end ArithmeticResults
