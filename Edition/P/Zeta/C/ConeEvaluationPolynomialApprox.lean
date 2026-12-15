/- Reading edition
Assuming the main approximation and band approximant hypotheses, shows that for most
primes the cone prime evaluation is approximated within Θ to the power −A once i0 exceeds
a logarithmic threshold.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.C.ConeEvalApproxForMostPrimes
public import P.Zeta.C.ConeEvalOrderTheorem
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem conePrimeEval_approx_theta_power (hTS : BlockIndex3.MainApproximation) (hRH2 : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →

      sc.ω.ForMostGoodPrimes (Θ ^ (-(A : ℝ))) fun P =>
        ApproxLe (Θ ^ (-(A : ℝ))) (conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P)
          (hkLe4 sc.n ϖ r 0 g f P) := by
  obtain ⟨thresholdP, hP⟩ := ConeEvalApprox.exists_constants_cone_eval_approx hTS hRH2
  obtain ⟨thresholdO, hO⟩ := ConeEvalOrderTheorem.order hTS hRH2
  refine ⟨max thresholdP thresholdO, fun ce hce A => ?_⟩
  obtain ⟨A', thetaExponent, hAPrime⟩ := hO ce ((le_max_right _ _).trans hce) A
  obtain ⟨C, hCSpec, hP'⟩ := hP ce ((le_max_left _ _).trans hce) A'
  refine ⟨C, max hCSpec thetaExponent, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn hrAux hHundredLe hThetaPow hNormY hβ hη ϖ i₀ hC hK hϖ f hf ht
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hW.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hOneLeG : (1 : ℝ) ≤ sc.G := (one_le_pow₀ hOneLeBetaMulT).trans hG
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hWideScale : ∀ c' : ℕ, c' ≤ max hCSpec thetaExponent → GridParameters c' sc g sc.T := fun c' hc => GridParameters.antitone_exponent2 hW hOneLeT hc
  have mG : ∀ c' : ℕ, c' ≤ max hCSpec thetaExponent → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc =>
    (pow_le_pow_right₀ hOneLeBetaMulT hc).trans hG
  have hGPowLe : ∀ c' : ℕ, c' ≤ max hCSpec thetaExponent → sc.G ^ c' ≤ sc.ω.Λ := fun c' hc =>
    (pow_le_pow_right₀ hOneLeG hc).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ max hCSpec thetaExponent → Θ ^ c' ≤ sc.T := fun c' hc =>
    (pow_le_pow_right₀ hOneLeTheta hc).trans hThetaPow
  have hBase := hP' w sc g (ScaleConditions2.mono (le_max_left _ _) hR) (hWideScale _ (le_max_left _ _)) (mG _ (le_max_left _ _)) hT
    (hGPowLe _ (le_max_left _ _)) he Θ r k h1 hk hrn hrAux hHundredLe (mΘ _ (le_max_left _ _)) hNormY hβ hη ϖ i₀ hC hK hϖ f hf ht
  exact hAPrime w sc g (ScaleConditions2.mono (le_max_right _ _) hR) (hWideScale _ (le_max_right _ _)) (mG _ (le_max_right _ _)) hT
    (hGPowLe _ (le_max_right _ _)) he Θ r k h1 hk hrn hrAux hHundredLe (mΘ _ (le_max_right _ _)) hNormY hβ hη ϖ i₀ hK hϖ f hf ht hBase

end ZetaTheory.Full2
