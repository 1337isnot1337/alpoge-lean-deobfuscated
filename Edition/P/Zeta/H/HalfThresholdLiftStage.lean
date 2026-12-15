/- Reading edition
Packages the scale, modulus, depth, and error hypotheses for a half-threshold lift
involving two families of bounded grid profiles.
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

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

structure satisfiesStageHypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] (q q₁ q₁' q₂ q₃ : ℕ)
    (a b : σ → WeightSystem) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ Condition const2 em : ℝ) : Prop where
  scale9 : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h
  step : BandScaleBounds c Θ sc h η (Fintype.card σ)
  mLeN : (m : ℝ) ≤ sc.n
  r_le : (r : ℝ) ≤ sc.n
  hAWithin : ∀ α, (a α).withinBounds m 0 (topScaleIndex η)
  bounds5 : ∀ α, (b α).withinBounds r k₀ ⌈Real.log 2 / η⌉
  hKZeroNonpos : k₀ ≤ 0
  scaled_bound_le : Real.exp (-(k₀ * η)) ≤ Θ
  qBound2 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  hQTwoScale : (q₂ : ℝ) * sc.T ^ 10 ≤ q
  hQOnePrimeScale : (q₁' : ℝ) * sc.T ^ 10 ≤ q₁
  hQOnePrimeLeQTwo : (q₁' : ℝ) * sc.T ^ 10 ≤ q₂
  hQThreeScale : (q₃ : ℝ) * sc.T ^ 10 ≤ q₁'
  hQLower14 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃
  qCondition : Real.log q ≤ Θ
  hOneLeR : 1 ≤ R
  rLeTheta : R ≤ Θ
  nonempty : Nonempty σ
  D_nonneg : 0 ≤ D
  hDLe15 : D ≤ h * sc.T
  hBlockEq5 : Condition = sc.T ^ (1 / 1000 : ℝ)
  oNonneg : 0 ≤ o
  scaled_neg_pow_le_neg_pow : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  firstNonneg : 0 ≤ δ
  hULower8 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  hULe6 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  hDeltaNonneg3 : 0 ≤ δ₁
  hEmNonneg : 0 ≤ em
  hConstNonneg7 : 0 ≤ const2
  eNonneg2 : 0 ≤ e
  power_bound : e ≤ 1
  hConstLe3 : const2 ≤ sc.T ^ (1 / 100 : ℝ)

end ZetaTheory.DefectVanishesOn.HalfThresholdStage
