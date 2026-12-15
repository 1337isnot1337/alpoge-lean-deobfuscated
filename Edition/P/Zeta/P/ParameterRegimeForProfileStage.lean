/- Reading edition
Collects the scale, step, profile and error assumptions for a single stage. The bounds
include 0 ≤ D ≤ hT and a window for U between one tenth and one half of T^(1/1000).
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

structure satisfiesStageHypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] (N' eq eq₂ q₃ : ℕ)
    (k₀ : ℤ) (a b : σ → WeightSystem) (D R o e U δ δ₁ Condition const2 em : ℝ) : Prop where
  scale9 : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h
  n_eq : sc.n = n
  step : BandScaleBounds c Θ sc h η (Fintype.card σ)
  alphaSizeBound : Θ ^ 25 ≤ N'
  hNLeTwoTheta : (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  hNDLe3 : N' * D ≤ h * sc.T / 2
  mLeN : (m : ℝ) ≤ n
  etaPos : 0 < η
  etaLe : η ≤ 1 / 10000
  hAWithin : ∀ α, (a α).withinBounds m 0 (topScaleIndex η)
  hBounded15 : ∀ α, (b α).withinBounds r k₀ ⌈Real.log 2 / η⌉
  hKZeroNonpos : k₀ ≤ 0
  logScaleLeN : c * Real.log (h * sc.T) ≤ n
  scaleLeTwoPowEqTwo : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂
  etaLeInvLogCube : η ≤ (eq * Real.log 2) ^ (-3 : ℝ)
  scaled_bound_le : Real.exp (-(k₀ * η)) ≤ Θ
  twoPowEqTwoMulLe : ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq
  qThreeMulLe : (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂
  hQLower16 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃
  qCondition : eq * Real.log 2 ≤ Θ
  hOneLeR : 1 ≤ R
  rLeTheta : R ≤ Θ
  nonempty : Nonempty σ
  r_le : (r : ℝ) ≤ sc.n
  hBlockEq5 : Condition = sc.T ^ (1 / 1000 : ℝ)
  D_nonneg : 0 ≤ D
  hDLe20 : D ≤ h * sc.T
  eNonneg2 : 0 ≤ e
  power_bound : e ≤ 1 / 2
  oNonneg : 0 ≤ o
  scaled_neg_pow_le_neg_pow : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  firstNonneg : 0 ≤ δ
  hULower8 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  hULe6 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  hDeltaNonneg9 : 0 ≤ δ₁
  hEmNonneg : 0 ≤ em
  hConstNonneg7 : 0 ≤ const2
  hLeTPow2 : const2 ≤ sc.T ^ (1 / 100 : ℝ)

end ZetaTheory.DefectVanishesOn.StageAssembly
