/- Reading edition
Shows pointwise smaller weights give smaller approximants up to a decay term, extends this
to regular families, and combines both to compare regular families at nested moduli.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.L.LevelOneShiftComparison
public import P.Zeta.F.FineToCoarseFamilyComparison
public import P.Zeta.S.ShiftComparisonOfApproximants

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a b : ℕ → ℝ → ℝ≥0}

theorem le_of_pointwise_le (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q] [NeZero Q'] (J : w.VanishingWeights sc Q a)
    (J' : w.VanishingWeights sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : isAdmissible2 sc) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (addLiftedResidue Q Q') J.toRationalApproximantFamily.toStructuralData J'.toRationalApproximantFamily.toStructuralData (lowDigitSum sc 1) := by
  exact ShiftLevelOne.le_shift_lifts hab J J' hQ hT

theorem le_regular_of_le (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.VanishingWeights sc Q a)
    (hBVanishing : w.VanishingWeights sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (hZetaAux : w.VanishingWeights sc Q₂ a)
    {ζ : CellStableFamily w sc q b} (hζ : CellApproximationBounds ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : isAdmissible2 sc) :
    Le (addLiftedResidue Q q) J.toRationalApproximantFamily.toStructuralData ζ.toStructuralData (lowDigitSum sc 1) := by
  exact RefinementComparison.le_coarse_of_fine_family hab J hBVanishing hQ₂ hLogQTwoLe hZetaAux hζ hQ hLogQBound4 hT

theorem exists_le_of_weights_mono : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.VanishingWeights sc Q a)
    (_J' : w.VanishingWeights sc Q b) {Q₂ : ℕ} [NeZero Q₂] (hZetaAux : w.VanishingWeights sc Q₂ a) {ζ : CellStableFamily w sc q a} {ζ' : CellStableFamily w sc q' b}, CellApproximationBounds ζ → CellApproximationBounds ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → isAdmissible2 sc →
    Le (addLiftedResidue q q') ζ.toStructuralData ζ'.toStructuralData (lowDigitSum sc 2) := by
  exact ShiftComparison3.exists_exponent_le_approximants

end ZetaTheory.PrimePowerApproximation
