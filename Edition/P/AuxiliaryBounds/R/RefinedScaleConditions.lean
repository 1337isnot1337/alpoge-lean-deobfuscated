/- Reading edition
Defines when one scale is a refinement of another relative to a grid, raising the main
parameter to a power with compatible error and growth bounds, and records the data of a
refinement step.
-/

module
public import P.AuxiliaryBounds.B.BalancedWitnessPowerRescaling
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def isRefinedScale (w : Setup2 L) (c₁ k : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (sc' : InfiniteDepthScaling) : Prop :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.HasBalancedWitness c₁ sc' g

structure CompositeModulusData (w : Setup2 L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (targetModulus : κ → ℕ)
    [∀ α, NeZero (targetModulus α)] (commonModulus : ℕ) [NeZero commonModulus] where
  sc : InfiniteDepthScaling
  sc₁ : InfiniteDepthScaling
  g : ExtendedGridPoint
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  compat13 : w.HasBalancedWitness c sc g
  inv_T_le_eta : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : Place2 L
  hPrimeEqQZero : p₀.1.P = q₀
  hqZeroSplit : (q₀ : ℕ) ∈ splitPrimes L
  hLogQBound5 : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  hConstants2 : κ → TowerConstants2 g Lp
  iA : κ → ℕ
  tA : κ → ℕ
  K_le_two_L : g.K ≤ 2 * Lp
  hExpLEtaBound : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K
  hTilesOneOnInterval : ∀ α i, iA α ≤ i → i < tA α → (hConstants2 α).hConstants2 i = 1
  hTilesZeroAbove : ∀ α i, tA α ≤ i → (hConstants2 α).hConstants2 i = 0
  hTilesNLe2 : ∀ α, (hConstants2 α).n ≤ sc.n
  Qs : Finset Nat.Primes
  hQsSpec : ∀ Q ∈ Qs, Good L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (tA α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  hModulusProduct : ∀ α, targetModulus α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  hQFactorization : ∀ α, commonModulus = targetModulus α * v' α
  hPowerLower5 : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((hConstants2 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  hTPowLeVOne : sc.T ^ c ≤ (v₁ : ℝ)
  hNZeroLower : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  hCardMulLogQLeZ : (Fintype.card w.D : ℝ) * Real.log commonModulus ≤ z
  hZLeT5 : z ≤ sc.T
  weightsA : ∀ α, w.VanishingWeights sc₁ 1 (targetModulus α) (g.bandIndicatorProfile (iA α) (tA α))
  JB : ∀ α, w.VanishingWeights sc σ commonModulus ((hConstants2 α).truncatedDifferenceProfile (iA α))
  R : ℝ
  heightA : ℝ
  heightB : ℝ
  ε : ℝ
  hAControl : w.CombinedApproxBound weightsA R heightA ε
  hBControl2 : w.CombinedApproxBound JB R heightB ε
  one_le_radius2 : 1 ≤ R
  hRPowLeBeta : R ^ c ≤ g.β
  hHeightALeG : heightA ≤ sc.G
  hHeightBLeG : heightB ≤ sc.G
  hEpsNonneg2 : 0 ≤ ε
  eps_le_one : ε ≤ 1
  Ps : Finset (Place2 L)
  hPsSpec : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.supportedSet < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (tA α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → Place2 L → ℝ
  radius7 : Place2 L → ℝ
  hWeightRange : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  hLeSupWeight : ∀ α p, s α p ≤ radius7 p
  hSupWeightNonneg : ∀ p, 0 ≤ radius7 p
  a₂ : ℝ
  hATwoLower : g.β / sc.T ≤ a₂
  hATwoUpper : a₂ ≤ g.β * sc.T
  hBetaExpLeATwo : ∀ α, g.β * Real.exp (tA α * g.η) ≤ a₂
  sc' : InfiniteDepthScaling
  scaleAPrime : InfiniteDepthScaling
  innerScale : InfiniteDepthScaling
  unitScale : InfiniteDepthScaling
  inner' : isRefinedScale w c₁ 20 sc g sc'
  hInnerScale : isRefinedScale w c₁ k sc g innerScale
  n₁' : scaleAPrime.n = 1
  ω₁' : scaleAPrime.ω = sc'.ω
  T₁' : scaleAPrime.T = sc'.T
  e₁' : scaleAPrime.e = sc'.e
  τ₁' : scaleAPrime.τ = sc'.τ
  scOne_G_eq : scaleAPrime.G = sc'.G
  hLoPrimeEq2 : scaleAPrime.lo = sc'.lo
  Y₁' : scaleAPrime.Y = sc'.Y
  hNEqOne : unitScale.n = 1
  hOmegaEq5 : unitScale.ω = innerScale.ω
  hTEq6 : unitScale.T = innerScale.T
  hEEq3 : unitScale.e = innerScale.e
  hTauEq5 : unitScale.τ = innerScale.τ
  hGEq14 : unitScale.G = innerScale.G
  hLoEq2 : unitScale.lo = innerScale.lo
  hYEq6 : unitScale.Y = innerScale.Y
  N : ℕ
  hNPos8 : 0 < N
  pow_le_count : sc'.T ^ c₁ ≤ N
  count_le_pow_add_one : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end ZeroEstimates.Field.Quantitative2
