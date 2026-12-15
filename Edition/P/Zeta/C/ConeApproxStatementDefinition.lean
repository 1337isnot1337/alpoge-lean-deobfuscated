/- Reading edition
Defines the proposition packaging cone approximation with explicit error accounting, and
shows it implies that saturated prime evaluations approximate budget evaluations within
Θ^(−A) for most good primes.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
import P.Zeta.B.BudgetApproxSplitting
import P.Zeta.E.EvaluationEquivarianceFacts
import P.Zeta.C.CoarsenedScalingTransferBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

def coneApproxStatement : Prop := ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (Q q₁ : ℕ) (_ : NeZero Q) (_ : NeZero q₁) (ξ : StructuralData w (∀ _ : Unit × Fin (m + 1), ZMod Q))
      (y : StructuralData w (∀ _ : Unit × Fin (m + 1), ZMod q₁)) (τ' δ ε o Z : ℝ),
      100 ≤ Z ∧ Z ^ 1000000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ Z ∧ sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ ∧
      0 < τ' ∧ τ' ≤ sc.τ ∧ 10 * sc.Y ^ sc.n ≤ τ' * q₁ ∧ Real.log q₁ ≤ Z ∧
      (q₁ : ℝ) ≤ τ' * Q ∧ Real.log Q ≤ Z ∧
      ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z ∧ (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z ∧
      Le liftAdd ξ (StructuralData.addFamily (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily ((5 * r - k : ℕ) : ℝ≥0)) y) δ ∧
      o ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ TransferCertificate.HasUniformPathApproximation ξ (sc.G ^ 5) (sc.G ^ 31) o ∧ TransferCertificate.HasUniformPathApproximation y (sc.G ^ 5) (sc.G ^ 31) o ∧
      HasPrimewiseApproximation sc τ' ξ (hkLe4 sc.n ϖ m k g f) ε ∧
      HasPrimewiseApproximation sc τ' y (fun P E => if h : 7 ≤ (P : ℕ) then ZeroEstimates.Cone.coneSum2 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else 0) ε ∧
      2 * ε + PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-(A : ℝ)) ∧ δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-(A : ℝ))

theorem cone_approx_of_statement (hMain24 : coneApproxStatement) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.ForMostGoodPrimes (Θ ^ (-(A : ℝ))) fun P =>
        ApproxLe (Θ ^ (-(A : ℝ))) (hkLe4 sc.n ϖ m k g f P) (budgetConePrimeEval (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  obtain ⟨c₀, hMain24⟩ := hMain24
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c, hc⟩ := hMain24 ce hce A
  refine ⟨C, c, ?_⟩
  intro w sc g hR hDense hG hScaleOk hGPowLeLambda he Θ r m k hm hAuxBound hrn hRAux hΘ hThetaLeT hNormY hβ hη ϖ i₀ hi₀ hIZeroLeK hϖ f hf hft
  obtain ⟨Q, q₁, _, _, ξ, y, τ', δ, ε, o, Z, hZSpec, hZT, hNLogYLeZ, hΛ, hτ, hTauLe, hqLower, hXSqLog, hQ, hLogQ, hθ, hSigma, hle, ho,
    hAdmissible23, hyR, hξ, hy, hkAux4, hε2⟩ := hc w sc g hR hDense hG hScaleOk hGPowLeLambda he Θ r m k hm hAuxBound hrn hRAux hΘ hThetaLeT hNormY hβ hη ϖ i₀
      hi₀ hIZeroLeK hϖ f hf hft
  have hmn' : m ≤ sc.n := by omega
  have hVarpiFamilyAtP := fun P => eqv_saturatedPrimeEval (w := w) sc.n ϖ m k g hf P
  have hCeilFamilyAtP := fun P => eqv_coneEval_tiered (w := w) sc.n m hmn' g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P
  have hD := GradedTransfer.coarsen_approxLe_add_partition (σ := Unit × Fin (m + 1)) (Q := fun _ => Q) (q := fun _ => q₁) hScaleOk he hΛ hZSpec hZT
    hNLogYLeZ hτ hTauLe hSigma (fun _ => hqLower) (fun _ => hXSqLog) (fun _ => hQ) (fun _ => hLogQ) _ hθ hle ho hAdmissible23 hyR hVarpiFamilyAtP hCeilFamilyAtP hξ hy
  have hThetaNegRpowPos : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hmn : m ≤ sc.n := by omega
  unfold PrimeWeights2.ForMostGoodPrimes at hD ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) (hD.trans hkAux4)
  intro P
  simp only [Finset.mem_filter]
  refine fun ⟨hLeft, hRight⟩ => ⟨hLeft, fun hP => hRight ?_⟩
  by_cases h7 : 7 ≤ (P : ℕ)
  · refine approxLe_budget_split r m k sc.n g i₀ _ _ P h7 hmn ?_
    intro E E' hE
    have := hP E E' hE
    simp only [dif_pos h7] at this
    exact this.trans hε2
  · intro E E' hE
    simp only [hkLe4, budgetConePrimeEval, dif_neg h7, dist_self]
    exact hThetaNegRpowPos.le

end ZetaTheory.Full2.ConeApproximationAssembly
