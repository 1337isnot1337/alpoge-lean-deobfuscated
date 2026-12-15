/- Reading edition
Defines a parameter bundle pairing an even-depth scaling and a unit-depth scaling over a
common prime weighting with an extended grid, prime modulus, harmonic-balance conditions,
and exponential growth inequalities.
-/

module
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.P.PrimeWeightingWithUniformBoxBound
public import P.ZeroEstimates.E.ExponentialGridParameterChoice
public import P.ZeroEstimates.L.LogPowerEventualLinearBound
public import P.ZeroEstimates.P.PowerBoundsAndInfiniteDepthScaling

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
  tauLe : sc.Y ≤ 4 * sc.lo
  hScaleValid : ScaleConditions2 c' sc g
  hLogYLeEll : Real.log sc.Y ≤ ℓ
  hEllLeM3 : ℓ ≤ m
  hEllPowLeM2 : ℓ ^ c ≤ m
  etaLe : g.η ≤ ((m : ℝ) ^ c')⁻¹
  hParameterBound7 : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  hBetaEtaBound : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  hTPowBound5 : (m : ℝ) ^ c' ≤ sc.T
  hProductLeModulus : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  hLogModulusLeMEllSq : k * Real.log q₀ ≤ m * ℓ ^ 2
  hFamilyLowerBounds : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + auxExponent + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + auxExponent + b)
  hGrowthScaleValid : ScaleConditions2 growthExponent3 sc g
  hLogQBound5 : (q₀ : ℝ) ≤ sc.T
  hKLe12 : g.K ≤ 2 * L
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
  hValidScale7 : GridParameters cH sc g T'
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
