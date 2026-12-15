/- Reading edition
Defines a bundled hypothesis collecting an environment, size, radius and nonnegativity
constraints on many scale parameters, and shows it is monotone in the leading constant.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

structure ScaleConditions2 (c : ℕ) (Θ : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ]
    [DecidableEq Φ] (k₀ : ℤ) (z lo U radius3 US zc δ δ₁ o e Λ : ℝ) : Prop where
  env : WeightedStepFiberCompatibility.ScaleBounds7 c Θ sc h η (Fintype.card (GridParameters Φ β r))
  hSizeLeTheta : (segmentDegree β r : ℝ) ≤ Θ
  valLeOne : z ≤ Θ
  scaled_bound_le : Real.exp (-(k₀ * η)) ≤ Θ
  hInvBetaLeTheta : 1 / β ≤ Θ
  r_le : r ≤ sc.n
  exists_good_modulus : WeightedStepFiberCompatibility.HasUniformWeightApproximations w sc h η r k₀ (logTwoIndex η) radius3 US zc
  hRadiusLeLo : radius3 ≤ lo
  hRadiusLe4 : radius3 ≤ sc.T ^ (1 / 2000 : ℝ)
  hUAddLogLeUS : U + 30 * Real.log sc.T ≤ US
  hUSLe : US ≤ sc.T ^ (1 / 1000 : ℝ)
  hULower8 : z + 20 * Real.log sc.T + sc.T ^ (1 / 2000 : ℝ) ≤ U
  log_h_le_log_mul : Real.log h ≤ sc.T ^ (1 / 4000 : ℝ)
  hRadiusAddLeUS : radius3 + 2 * sc.T ^ (1 / 4000 : ℝ) + 40 * Real.log sc.T ≤ US
  card_le : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ)
  hLeThetaSq : radius3 ≤ Θ ^ 2
  firstNonneg : 0 ≤ δ
  deltaNonneg : 0 ≤ δ₁
  oNonneg : 0 ≤ o
  eNonneg2 : 0 ≤ e
  lambdaNonneg : 0 ≤ Λ

theorem ScaleConditions2.mono {c c' : ℕ} {Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U radius3 US zc δ δ₁ o e Λ : ℝ} (hc : c ≤ c')
    (hR : ScaleConditions2 c' Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ) :
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ :=
  { hR with env := WeightedStepFiberCompatibility.ScaleBounds7.mono hc hR.env }

end ZetaTheory.SieveParams
