/- Reading edition
Under large-parameter hypotheses, proves that for most good primes the saturated
evaluation with no low weights is approximated by the budget cone evaluation with a
digit-sum error bound.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
import P.Zeta.T.ThreePointNodeEvaluation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem saturated_eval_approx_budget_cone : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl logTwoSteps : ℕ, sc.ω.ForMostGoodPrimes (PrimePowerApproximation.lowDigitSum sc 6) fun P =>
        ApproxLe (PrimePowerApproximation.lowDigitSum sc 6) (hkLe4 sc.n ϖ 0 r g f P) (budgetConePrimeEval (w := w) r 0 r sc.n g i₁ kl logTwoSteps P) := by
  exact ConeApproximationAssembly.saturated_eval_approx_budget_cone

end ZetaTheory.Full2
