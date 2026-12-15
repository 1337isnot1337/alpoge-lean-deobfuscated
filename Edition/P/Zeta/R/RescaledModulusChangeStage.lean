/- Reading edition
Collects scale, grid depth, modulus, and error hypotheses and defines a graded family by
changing modulus at threshold one tenth and scaling by ten.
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

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

structure satisfiesStageHypotheses (ce c : ℕ) (Θ B x : ℝ) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
    (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ Condition const2 em : ℝ) : Prop where
  scale9 : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h
  step : BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1)))
  betaPos : 0 < β
  hBetaSmall2 : β ≤ 1 / 500
  etaPos : 0 < η
  etaLe : η ≤ 1 / 10000
  hOneLeR2 : 1 ≤ r
  depth : HasBandSupport η m g
  joinShiftedUnit : ∀ α k, overlapsBetaWindow η β k → r ≤ g α k
  hKZeroNonpos : k₀ ≤ 0
  mLeN : (m : ℝ) ≤ sc.n
  scaled_bound_le : Real.exp (-(k₀ * η)) ≤ Θ
  qBound2 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  qOneLower : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁
  qCondition : Real.log q ≤ Θ
  hOneLeR : 1 ≤ R
  hRLeTheta2 : R ≤ Θ
  nonempty : Nonempty σ₀
  r_le : (r : ℝ) ≤ sc.n
  hBlockEq3 : Condition = sc.T ^ (1 / 1000 : ℝ)
  D_nonneg : 0 ≤ D
  hDepthLe4 : D ≤ h * sc.T
  hOffsetNonneg3 : 0 ≤ o
  scaled_neg_pow_le_neg_pow : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  hDeltaNonneg8 : 0 ≤ δ
  hULower8 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  hULe6 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  hDeltaOneNonneg2 : 0 ≤ δ₁
  hEmNonneg : 0 ≤ em
  hDNonneg9 : 0 ≤ const2
  hENonneg8 : 0 ≤ e
  power_bound : e ≤ 1
  hConstBound7 : const2 ≤ sc.T ^ (1 / 100 : ℝ)

def rescaledModulusChange {w : Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] (q₁ : ℕ) [NeZero q₁]
    (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : σ => q)) : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : σ => q) :=
  StructuralData.smul 10 (changeModulus (1 / 10) (fun _ : σ => q₁) y)

end ZetaTheory.DefectVanishesOn.RescaledModulusStage
