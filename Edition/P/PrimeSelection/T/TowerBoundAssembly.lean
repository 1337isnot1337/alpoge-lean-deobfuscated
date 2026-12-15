/- Reading edition
Grid extension, an auxiliary estimate and a uniform rule bound yield uniform prime selection.
Given the resulting radical bound above a controlled cutoff, recover the explicit tower in
rational abc and the logarithmic gap estimate with constants 12 and 78.
-/

import P.PrimeSelection.L.LiftBoundReductionStatements
import P.Arithmetic.L.LevelInductionApproximationFramework
import P.ExplicitBounds.P.PrimeFrameEstimateParameters

namespace ArithmeticCore.PrimeBounds
def explicitGrowth (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.PrimeLifting.growthParameter n * 530)
end ArithmeticCore.PrimeBounds

noncomputable section
namespace ArithmeticCore.PrimeBounds
open E AuxiliaryTheory PrimeLifting

def PrimeFrameWithPrescribedSizes : Prop := ∀ {A : ArithmeticModel} (d : DegreeTheory A), d.DegreeEstimates 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((ArithBounds.orderCutoff 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (growthParameter n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : ArithBounds.PrimeFrameData d n,
      ArithBounds.PrimeFrameScaleBounds S (growthParameter n) J t ∧
    ArithBounds.LargeScaleConditions n (growthParameter n) (growthParameter n * 530) S.degreeEstimateConstant J t ∧ S.sizes = 𝔖
def IntermediateScaleBound : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (growthParameter n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (growthParameter n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def CutoffBound : Prop := ∀ j : ℕ, 2 ≤ j → AbcCriteria.cutoffAt (enlargeGrowth explicitGrowth) j ≤ StatementData.expTower 2 (12 * j + 65)

def PrimeFrameOfLifts : Prop := LiftFamily → PrimeFrameWithPrescribedSizes
def RuleLiftOfScaleAndFrame : Prop := IntermediateScaleBound → PrimeFrameWithPrescribedSizes → UniformRuleLiftBound explicitGrowth
def CutoffReduction : Prop := AbcCriteria.SizeBound → HeightBound → CutoffBound

theorem assemble_uniform_bound
    (span : PolynomialElimination.GridExtension PolynomialElimination.gridBound)
    (hAuxiliaryEstimate : AuxiliaryEstimate auxiliaryHeight)
    (deriveLengthBound : scaleToLengthReduction) (loc : lengthToSelectionReduction)
    (selectPrimeOfVanishing : AbcCriteria.PrimeSelectionOfNullVanishing)
    {L : ℕ → ℕ → ℕ} (rule : UniformRuleLiftBound L) :
    AbcCriteria.UniformBound PrimeSelectionBound (enlargeGrowth L) :=
  selectPrimeOfVanishing _ (loc span _ (deriveLengthBound hAuxiliaryEstimate L rule))

section
variable (hAboveCutoff : ∀ j, 2 ≤ j →
    AbcCriteria.LogRadicalLowerBoundAboveCutoff j (AbcCriteria.cutoffAt (enlargeGrowth explicitGrowth) j))
  (hCutoffBound : CutoffBound)
include hAboveCutoff hCutoffBound

theorem natural_inequality_tower (nat : AbcCriteria.ThresholdReduction) (n : ℕ) :
    StatementData.AbcInequalityAt (1 / (n + 1))
      (StatementData.expTower 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (hCutoffBound _ (by omega)) (hAboveCutoff _ (by omega))

theorem log_gap_12_78 (h : AbcCriteria.LogGapReduction) : AbcCriteria.LogGap (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, hCutoffBound j hj, hAboveCutoff j hj⟩
end

end ArithmeticCore.PrimeBounds
