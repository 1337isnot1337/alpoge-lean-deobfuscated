/- Reading edition
Shows the first moment of a plane height configuration splits over its points, line first
moments sum with factor p+1, and squared norms over parallel and incident lines bound the
total norm.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveDimensionLowerBound
public import P.PrimeCoordinates.P.PlaneCurveHeightDimensionBounds
public import P.Auxiliary.G.GradedJetMapOnProjectiveFiltrations
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
import P.PrimeCoordinates.P.ProjectiveLineFirstMomentsPart2
import P.PrimeCoordinates.F.FrobeniusPlaneCurveLimitInequality

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) K]

theorem ProjectivePlaneFiltrationData.plane_first_moment_eq_sum (P : ProjectivePlaneFiltrationData p M) :
    P.weightedBoxSum.mean2 = P.c.z.mean2 + ∑ j, ∑ a, (P.z j a).mean2 := by
  exact GradedEstimates2.plane_first_moment_eq_sum P P.integerStep_H
theorem ProjectivePlaneFiltrationData.sum_line_first_moments (P : ProjectivePlaneFiltrationData p M) : ∑ j, (P.parallelLineFiber j).mean2 + ∑ a, ∑ b, (P.incidentLineFiber a b).mean2 =
    (p + 1) * (P.c.z.mean2 + ∑ j, ∑ a, (P.z j a).mean2) := by
  exact GradedEstimates2.sum_line_first_moments P
theorem ProjectivePlaneFiltrationData.count2 (P : ProjectivePlaneFiltrationData p M) : ∑ j, norm2 (P.parallelLineFiber j) ^ 2 + ∑ a, ∑ b, norm2 (P.incidentLineFiber a b) ^ 2 -
    p * (norm2 P.c.z ^ 2 + ∑ j, ∑ a, norm2 (P.z j a) ^ 2) ≤ norm2 P.weightedBoxSum ^ 2 := by
  obtain ⟨n, hl, hu⟩ := (P.model_integral_pos.and P.model_integral_le_pow).exists
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    simpa using GradedEstimates2.sum_const_projectiveLine (p := p) (1 : ℝ)
  have key := hl.trans hu
  simp only [linearMomentDeficit, quadraticMomentDeficit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, hc] at key
  linear_combination 2 * key + (2 * n + 3 - 2 * (p ^ 2 + p + 1) * P.c.R : ℝ) * P.plane_first_moment_eq_sum +
    (2 * (p + 1) * P.c.R - 1 : ℝ) * P.sum_line_first_moments
variable [CharP K p] [PerfectRing K p]
theorem importedPlaneHeightTheorem (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z
    let scaledZ : M.F := ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z'
    ∑ j, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j)) ^ 2 +
        ∑ a, ∑ b, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (incidentLineFamily z a b)) ^ 2 -
        p * (norm2 z₀ ^ 2 + ∑ j, ∑ a, norm2 (z j a) ^ 2) ≤
      norm2 (supportFiberLimit p (primeFieldProjectivePoints p K)
              (extendProjectiveFamily p fun j => (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j)).gradedJetSpace f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • scaledZ) ^ 2 := by
  exact GradedEstimates2.lhs_le_rhs_of_integer_bound ProjectivePlaneFiltrationData.count2 ProjectivePlaneFiltrationData.integerStep_H f c z s
end AuxiliaryTheory.PrimeCoordinates
