/- Reading edition
Defines data linking scales of depths 2m and one with common parameters, harmonic balance
conditions, grid estimates, and lower bounds on powers of a chosen prime.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.P.PrimeWeightingExistence
public import P.ZeroEstimates.E.ExponentialGridParameterChoice
public import P.ZeroEstimates.L.LogPowerEventualLinearBound
public import P.AuxiliaryBounds.E.ElementaryPowerBoundsForScales

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

structure CoupledDepthScaling (c c' growthExponent3 cH m : ℕ) where
  sc : InfiniteDepthScaling
  sc₁ : InfiniteDepthScaling
  g : ExtendedGridPoint
  L : ℕ
  q₀ : Nat.Primes
  ℓ : ℝ
  b : ℕ
  auxExponent : ℕ
  k : ℕ
  T' : ℝ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  hCPrimeLeM : c' ≤ m
  hTwoLeEll : 2 ≤ ℓ
  bound_spec : sc.Y ≤ 4 * sc.lo
  hScaleValid : ScalingGridBounds c' sc g
  hLogYLeEll : Real.log sc.Y ≤ ℓ
  hEllLeM3 : ℓ ≤ m
  hEllPowLeM2 : ℓ ^ c ≤ m
  etaLe2 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  hParameterBound7 : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  hBetaEtaBound : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  hTPowBound5 : (m : ℝ) ^ c' ≤ sc.T
  hProductLeModulus : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  hLogModulusLeMEllSq : k * Real.log q₀ ≤ m * ℓ ^ 2
  hFamilyLowerBounds : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + auxExponent + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + auxExponent + b)
  hGrowthScaleValid : ScalingGridBounds growthExponent3 sc g
  hLogQBound5 : (q₀ : ℝ) ≤ sc.T
  K_le_two_L : g.K ≤ 2 * L
  hExpLEtaBound : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  hBetaTPowLeQPowB : (g.β * sc.T) ^ growthExponent3 ≤ (q₀ : ℝ) ^ b
  hYBetaTPowLeQPowAux : sc.Y * (g.β * sc.T) ^ growthExponent3 ≤ (q₀ : ℝ) ^ auxExponent
  hExponentSumLeK : 2 * m + auxExponent + b ≤ k
  hKLogQLeT2 : k * Real.log q₀ ≤ sc.T
  hProductLeQPowK : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (growthExponent3 * (2 * m + 1)) ≤ (q₀ : ℝ) ^ k
  hMPowLeBeta : (m : ℝ) ^ (c' * growthExponent3) ≤ g.β
  hDepthExpressionBound : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * (k * Real.log q₀) +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  hTBound6 : sc.T ≤ T'
  hInvTPrimeLeE : T'⁻¹ ≤ sc.e
  hValidScale7 : GridSizeBounds cH sc g T'
  hBetaTPrimePowLeG : (g.β * T') ^ cH ≤ sc.G
  hTauUpper3 : sc.τ ≤ (T' ^ cH)⁻¹
  hInvBetaLeTau2 : g.β⁻¹ ≤ sc.τ
  hProductLeModulus2 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ k
  hModulusLower : sc.Y * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ auxExponent
  hExpMSqPowLeT : (Real.exp (L * g.η) * (m : ℝ) ^ 2) ^ 2 ≤ sc.T
  hLogQLeLEtaAdd : Real.log q₀ ≤ L * g.η + 3 / m
  hEtaLeInvM : g.η ≤ (m : ℝ)⁻¹
  hExponentLogQLeEllPow : ((auxExponent + b : ℕ) : ℝ) * Real.log q₀ ≤ ℓ ^ (c + 2)
  hLogTLeEll : Real.log sc.T ≤ ℓ
  hTwoLeExpLEta : 2 ≤ Real.exp (L * g.η)
  hEightCMLeT2 : 8 * c * m ≤ sc.T

end ZeroEstimates
